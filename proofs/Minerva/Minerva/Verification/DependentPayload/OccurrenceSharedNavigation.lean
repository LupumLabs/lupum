import Minerva.Verification.DependentPayload.OccurrenceSharedCost
import Minerva.Verification.DependentPayload.OccurrenceSharedEvaluation
import Minerva.Affect.DependentCode.SharedSourceNavigation

/-! Source-derived prefix views retain the same admitted source and frames.
Selected-path decoding and its supplied-token bridge are developed below these
primitive equations; these view equations do not validate a forged raw Run. -/

namespace Minerva.Verification.DependentPayload.OccurrenceShared.Navigation

open Aeneas Aeneas.Std Result WP dependent_occurrence_shared
open Minerva.Affect.DependentCode

set_option backward.isDefEq.respectTransparency false

def opposite : Layout → Layout
  | .Source => .ReassociatedHead
  | .ReassociatedHead => .Source

def visibleCount (view : CutView) : Usize :=
  if view.requested_cut < view.run.used_frames then view.requested_cut else view.run.used_frames

theorem view_exact (run : Run) (layout : Layout) :
    dependent_occurrence_shared.view run layout = ok ⟨run, run.requested_cut, layout⟩ := rfl

theorem restrict_exact (view : CutView) (cut : Usize) (bound : cut.val ≤ view.requested_cut.val) :
    dependent_occurrence_shared.restrict view cut = ok (.Ok { view with requested_cut := cut }) := by
  simp [dependent_occurrence_shared.restrict, show ¬ cut > view.requested_cut by scalar_tac]

theorem restrict_refusal (view : CutView) (cut : Usize) (late : view.requested_cut.val < cut.val) :
    dependent_occurrence_shared.restrict view cut = ok (.Err .Restriction) := by
  simp [dependent_occurrence_shared.restrict, show cut > view.requested_cut by scalar_tac]

theorem restrict_success_iff (view after : CutView) (cut : Usize) :
    dependent_occurrence_shared.restrict view cut = ok (.Ok after) ↔
      cut.val ≤ view.requested_cut.val ∧ after = { view with requested_cut := cut } := by
  by_cases bound : cut.val ≤ view.requested_cut.val
  · rw [restrict_exact view cut bound]
    simp [bound, eq_comm]
  · rw [restrict_refusal view cut (by omega)]
    simp [bound]

theorem restrict_identity (view : CutView) :
    dependent_occurrence_shared.restrict view view.requested_cut = ok (.Ok view) := by
  simpa using restrict_exact view view.requested_cut (Nat.le_refl _)

theorem restrict_composition (view : CutView) (middle earlier : Usize)
    (first : middle.val ≤ view.requested_cut.val) (second : earlier.val ≤ middle.val) :
    ∃ retained, dependent_occurrence_shared.restrict view middle = ok (.Ok retained) ∧
      dependent_occurrence_shared.restrict retained earlier =
        dependent_occurrence_shared.restrict view earlier := by
  refine ⟨{ view with requested_cut := middle }, restrict_exact view middle first, ?_⟩
  rw [restrict_exact _ earlier second, restrict_exact view earlier (by omega)]

theorem transport_exact (view : CutView) :
    dependent_occurrence_shared.transport view = ok { view with layout := opposite view.layout } := by
  rcases view with ⟨run, cut, layout⟩
  cases layout <;> rfl

theorem transport_involution (view : CutView) :
    (do let moved ← dependent_occurrence_shared.transport view
        dependent_occurrence_shared.transport moved) = ok view := by
  rcases view with ⟨run, cut, layout⟩
  cases layout <;> rfl

theorem restrict_transport (view : CutView) (cut : Usize) :
    (do let moved ← dependent_occurrence_shared.transport view
        dependent_occurrence_shared.restrict moved cut) =
      (do let result ← dependent_occurrence_shared.restrict view cut
          match result with
          | .Err error => ok (.Err error)
          | .Ok retained => do
              let moved ← dependent_occurrence_shared.transport retained
              ok (.Ok moved)) := by
  rcases view with ⟨run, requested, layout⟩
  cases layout <;> by_cases late : cut > requested <;>
    simp [dependent_occurrence_shared.transport, dependent_occurrence_shared.restrict, late] <;>
    scalar_tac

theorem retained_source_exact (view : CutView) :
    dependent_occurrence_shared.retained_source view = ok view.run.source := rfl

theorem prefix_seed_exact (view : CutView) :
    dependent_occurrence_shared.prefix_seed view = ok view.run.source.source.seed := rfl

theorem transport_keeps_run (view after : CutView)
    (returned : dependent_occurrence_shared.transport view = ok after) : after.run = view.run := by
  rw [transport_exact] at returned
  cases returned
  rfl

theorem restrict_keeps_run (view after : CutView) (cut : Usize)
    (returned : dependent_occurrence_shared.restrict view cut = ok (.Ok after)) : after.run = view.run := by
  obtain ⟨_, rfl⟩ := (restrict_success_iff view after cut).mp returned
  rfl

theorem frame_count_exact (view : CutView) :
    dependent_occurrence_shared.frame_count view = ok (visibleCount view) := by
  by_cases before : view.requested_cut < view.run.used_frames <;>
    simp [dependent_occurrence_shared.frame_count, visibleCount, before]

theorem visibleCount_value (view : CutView) :
    (visibleCount view).val = min view.requested_cut.val view.run.used_frames.val := by
  by_cases less : view.requested_cut.val < view.run.used_frames.val
  · have h : view.requested_cut < view.run.used_frames := by scalar_tac
    simp [visibleCount, h, Nat.min_eq_left (by omega : view.requested_cut.val ≤ view.run.used_frames.val)]
  · have h : ¬ view.requested_cut < view.run.used_frames := by scalar_tac
    simp [visibleCount, h, Nat.min_eq_right (by omega : view.run.used_frames.val ≤ view.requested_cut.val)]

theorem frame_lookup (view : CutView) (index : Usize) :
    dependent_occurrence_shared.frame view index = ok
      (if index.val < (visibleCount view).val then
        (view.run.scratch.frames.val[index.val]?).bind (·.value)
      else none) := by
  rw [dependent_occurrence_shared.frame, frame_count_exact]
  by_cases before : index.val < (visibleCount view).val
  · have h : ¬ index >= visibleCount view := by scalar_tac
    simp only [bind_tc_ok, h, ↓reduceIte, alloc.vec.Vec.deref, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, before]
    cases lookup : view.run.scratch.frames.val[index.val]? with
    | none => rfl
    | some slot => cases value : slot.value <;> simp [value]
  · have h : index >= visibleCount view := by scalar_tac
    simp only [bind_tc_ok, h, ↓reduceIte, if_neg before]

theorem frame_outside (view : CutView) (index : Usize)
    (outside : (visibleCount view).val ≤ index.val) :
    dependent_occurrence_shared.frame view index = ok none := by
  rw [frame_lookup]
  simp [show ¬ index.val < (visibleCount view).val by omega]

theorem frame_transport (view : CutView) (index : Usize) :
    (do let moved ← dependent_occurrence_shared.transport view
        dependent_occurrence_shared.frame moved index) =
      dependent_occurrence_shared.frame view index := by
  rw [transport_exact]
  simp [frame_lookup, visibleCount]

theorem release_of_last (view : CutView) (index : Usize) (last : Frame)
    (count : (visibleCount view).val = index.val + 1)
    (retained : dependent_occurrence_shared.frame view index = ok (some last)) :
    dependent_occurrence_shared.release view = ok last.accumulated_release := by
  obtain ⟨previous, sub, value⟩ := spec_imp_exists
    (Usize.sub_spec (x := visibleCount view) (y := 1#usize) (by scalar_tac))
  have same : previous = index := by
    apply UScalar.eq_of_val_eq
    have := value.1
    scalar_tac
  have live : visibleCount view ≠ 0#usize := by
    intro zero
    have value := congrArg UScalar.val zero
    change (visibleCount view).val = 0 at value
    omega
  simp [dependent_occurrence_shared.release, frame_count_exact, live, sub, same, retained]

theorem release_zero (view : CutView) (empty : visibleCount view = 0#usize) :
    dependent_occurrence_shared.release view = ok 0#usize := by
  simp [dependent_occurrence_shared.release, frame_count_exact, empty]

theorem available_of_release (view : CutView) (released endpoint : Usize)
    (returned : dependent_occurrence_shared.release view = ok released) :
    dependent_occurrence_shared.available view endpoint = ok (decide (released.val ≤ endpoint.val)) := by
  simp [dependent_occurrence_shared.available, returned]

theorem evaluate_site {ctx : Context} (source : Source) (scratch : Scratch) (completed : Usize)
    (snapshot : LawfulPackets ctx) (represented : Evaluation.Prefix source scratch completed snapshot)
    (terms : alloc.vec.Vec Term) (declaration : SharedSource.Decl)
    (typed : ∀ term ∈ terms.val.map Maps.term, term.Valid ctx declaration)
    (shape : SharedSource.Shape (terms.val.map Maps.term).length)
    (site : Scheduled.Site (shape.code (terms.val.map Maps.term)))
    (meter : Meter) (valid : Cost.Valid meter) :
    let slot := shape.slot site
    let selected := terms.val.get ⟨slot.val, by simpa using slot.isLt⟩
    ∃ result after, dependent_occurrence_shared.evaluate source scratch completed selected meter =
        ok (result, after) ∧ Cost.Valid after ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (result = .Err .Resource ∨ ∃ raw, result = .Ok raw ∧
        Maps.packet raw = some ⟨declaration.family,
          Scheduled.evalSite (shape.formed typed) snapshot.env () site⟩) := by
  dsimp only
  let index : Fin terms.val.length := ⟨(shape.slot site).val, by simpa using (shape.slot site).isLt⟩
  let selected := terms.val.get index
  have mapped : Maps.term selected = (terms.val.map Maps.term).get (shape.slot site) := by
    simp [selected, index, List.get_eq_getElem]
  have formation : (Maps.term selected).Valid ctx declaration := by
    rw [mapped]
    exact typed _ (List.get_mem _ _)
  obtain ⟨result, after, returned, afterValid, cost, refined⟩ :=
    represented.evaluate selected declaration formation meter valid
  refine ⟨result, after, returned, afterValid, cost, ?_⟩
  rcases refined with resource | ⟨raw, resultEq, decoded⟩
  · exact Or.inl resource
  · refine Or.inr ⟨raw, resultEq, ?_⟩
    rw [shape.evalSite_slot typed snapshot.env () site]
    let old : { term : SharedSource.Term // term.Valid ctx declaration } :=
      ⟨Maps.term selected, formation⟩
    let fresh : { term : SharedSource.Term // term.Valid ctx declaration } :=
      ⟨(terms.val.map Maps.term).get (shape.slot site), typed _ (List.get_mem _ _)⟩
    have same : old = fresh := Subtype.ext mapped
    have operation := congrArg (fun chosen : { term : SharedSource.Term // term.Valid ctx declaration } =>
      evalOperation (chosen.val.formed chosen.property) snapshot.env ()) same
    exact decoded.trans (congrArg (fun packet : Packet declaration.family =>
      (some ⟨declaration.family, packet⟩ : Option ((family : Family) × Packet family))) operation)

theorem store_at_site {ctx : Context} (source : Source) (scratch : Scratch) (completed : Usize)
    (snapshot : LawfulPackets ctx) (represented : Evaluation.Prefix source scratch completed snapshot)
    (terms : List SharedSource.Term) (declaration : SharedSource.Decl)
    (typed : ∀ term ∈ terms, term.Valid ctx declaration)
    (shape : SharedSource.Shape terms.length)
    (annotation : Has ctx declaration.origin (.read declaration.family.domain))
    (site : Scheduled.Site (shape.code terms)) (frame : Frame)
    (decoded : Maps.packet frame.packet = some ⟨declaration.family,
      Scheduled.evalSite (shape.formed typed) snapshot.env () site⟩)
    (capacity : completed.val < scratch.frames.val.length) (next : Usize)
    (increment : next.val = completed.val + 1) :
    ∃ after, dependent_occurrence_shared.store_frame scratch completed frame = ok (.Ok (), after) ∧
      Evaluation.Prefix source after next
        (Nested.extendAt annotation (shape.formed typed) snapshot site) := by
  rw [shape.extendAt_slot typed annotation snapshot site]
  apply represented.store annotation _ _ frame _ capacity next increment
  simpa only [shape.evalSite_slot typed snapshot.env () site] using decoded

def inputAt (input : OccSharedPathInput) (index : Nat) : Option SiteTag :=
  match input with
  | .Word word => word.val[index]?
  | .Address tags =>
      match tags.val[index]? with
      | some (.Site tag) => some tag
      | _ => none

def inputLength : OccSharedPathInput → Nat
  | .Word word => word.val.length
  | .Address tags => tags.val.length

theorem inputAt_bound (input : OccSharedPathInput) (index : Nat) (tag : SiteTag)
    (located : inputAt input index = some tag) : index < inputLength input := by
  cases input with
  | Word word => exact (List.getElem?_eq_some_iff.mp located).1
  | Address tags =>
      simp only [inputAt] at located
      cases lookup : tags.val[index]? with
      | none => simp [lookup] at located
      | some value => exact (List.getElem?_eq_some_iff.mp lookup).1

theorem read_input_total (input : OccSharedPathInput) (index : Usize) (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after, dependent_occurrence_shared.read_input input index meter = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (∀ tag, result = .Ok tag → inputAt input index.val = some tag) := by
  by_cases empty : meter.remaining = 0#usize
  · refine ⟨.Err .Resource, meter, Evaluation.read_input_resource input index meter empty,
      valid, Nat.le_refl _, rfl, ?_⟩
    intro tag impossible
    cases impossible
  · obtain ⟨after, charged, afterValid, spent, remaining⟩ :=
      Cost.tick_success meter .Input valid (by scalar_tac)
    cases input with
    | Word word =>
        rw [Evaluation.read_input_word word index meter after charged]
        cases located : word.val[index.val]? with
        | none => exact ⟨.Err .Path, after, rfl, afterValid, by omega, by omega, by simp⟩
        | some tag => exact ⟨.Ok tag, after, rfl, afterValid, by omega, by omega,
            by intro other same; cases same; exact located⟩
    | Address tags =>
        rw [Evaluation.read_input_address tags index meter after charged]
        cases located : tags.val[index.val]? with
        | none => exact ⟨.Err .Path, after, rfl, afterValid, by omega, by omega, by simp⟩
        | some tag =>
            cases tag with
            | Stop => exact ⟨.Err .Path, after, rfl, afterValid, by omega, by omega, by simp⟩
            | Site tag => exact ⟨.Ok tag, after, rfl, afterValid, by omega, by omega,
                by intro other same; cases same; simp [inputAt, located]⟩

theorem successor_total (value : Usize) :
    ∃ result, dependent_occurrence_shared.successor value = ok result := by
  cases next : Usize.checked_add value 1#usize <;>
    simp [dependent_occurrence_shared.successor, lift, next]

theorem successor_value (value next : Usize)
    (returned : dependent_occurrence_shared.successor value = ok (.Ok next)) :
    next.val = value.val + 1 := by
  have specification := Usize.checked_add_bv_spec value 1#usize
  cases checked : Usize.checked_add value 1#usize with
  | none => simp [dependent_occurrence_shared.successor, lift, checked] at returned
  | some result =>
      simp only [dependent_occurrence_shared.successor, lift, checked, bind_tc_ok,
        Result.ok.injEq, core.result.Result.Ok.injEq] at returned
      subst result
      rw [checked] at specification
      simpa using specification.2.1

theorem max_release_total (left right : Usize) :
    ∃ value, dependent_occurrence_shared.max_release left right = ok value ∧
      value.val = max left.val right.val := by
  by_cases less : left.val < right.val
  · have scalar : left < right := by simpa using less
    exact ⟨right, by simp [dependent_occurrence_shared.max_release, scalar],
      (Nat.max_eq_right (Nat.le_of_lt less)).symm⟩
  · have scalar : ¬ left < right := by simpa using less
    exact ⟨left, by simp [dependent_occurrence_shared.max_release, scalar],
      (Nat.max_eq_left (Nat.le_of_not_gt less)).symm⟩

private theorem tick_spent_bound (meter after : Meter) (charge : Charge)
    (valid : Cost.Valid meter) (result : core.result.Result Unit OccSharedError)
    (returned : dependent_occurrence_shared.tick meter charge = ok (result, after)) :
    after.work.spent.val ≤ meter.work.spent.val + 1 := by
  by_cases empty : meter.remaining = 0#usize
  · rw [Cost.tick_resource meter charge empty] at returned
    have same : meter = after := congrArg Prod.snd (Result.ok.inj returned)
    rw [← same]
    omega
  · obtain ⟨next, charged, _, spent, _⟩ := Cost.tick_success meter charge valid (by scalar_tac)
    rw [charged] at returned
    have same : next = after := congrArg Prod.snd (Result.ok.inj returned)
    rw [← same]
    omega

private theorem read_input_spent_bound (input : OccSharedPathInput) (index : Usize)
    (meter after : Meter) (valid : Cost.Valid meter) (result : core.result.Result SiteTag OccSharedError)
    (returned : dependent_occurrence_shared.read_input input index meter = ok (result, after)) :
    after.work.spent.val ≤ meter.work.spent.val + 1 := by
  by_cases empty : meter.remaining = 0#usize
  · rw [Evaluation.read_input_resource input index meter empty] at returned
    have same : meter = after := congrArg Prod.snd (Result.ok.inj returned)
    rw [← same]
    omega
  · obtain ⟨next, charged, _, spent, _⟩ := Cost.tick_success meter .Input valid (by scalar_tac)
    have same : next = after := by
      cases input with
      | Word word =>
          rw [Evaluation.read_input_word word index meter next charged] at returned
          exact congrArg Prod.snd (Result.ok.inj returned)
      | Address tags =>
          rw [Evaluation.read_input_address tags index meter next charged] at returned
          exact congrArg Prod.snd (Result.ok.inj returned)
    rw [← same]
    omega

private inductive StepEdge (level : Level) (input : OccSharedPathInput) (cursor : WalkCursor) : Walked → Prop
  | emitted {emitted slot next release : Usize}
      (located : level.nodes.val[cursor.node.val]? = some (.Emit emitted slot))
      (read : inputAt input cursor.cursor.val = some .Emit)
      (advanced : next.val = cursor.cursor.val + 1)
      (released : release.val = max cursor.release.val emitted.val) :
      StepEdge level input cursor (.Done ⟨next, slot, release⟩)
  | left {left right next : Usize}
      (located : level.nodes.val[cursor.node.val]? = some (.Choice left right))
      (read : inputAt input cursor.cursor.val = some .Left)
      (advanced : next.val = cursor.cursor.val + 1) :
      StepEdge level input cursor (.Continue ⟨left, next, cursor.release⟩)
  | right {left right next : Usize}
      (located : level.nodes.val[cursor.node.val]? = some (.Choice left right))
      (read : inputAt input cursor.cursor.val = some .Right)
      (advanced : next.val = cursor.cursor.val + 1) :
      StepEdge level input cursor (.Continue ⟨right, next, cursor.release⟩)
  | gated {gated child next release : Usize}
      (located : level.nodes.val[cursor.node.val]? = some (.Gate gated child))
      (read : inputAt input cursor.cursor.val = some .Gate)
      (advanced : next.val = cursor.cursor.val + 1)
      (released : release.val = max cursor.release.val gated.val) :
      StepEdge level input cursor (.Continue ⟨child, next, release⟩)
  | captured {entries : alloc.vec.Vec Usize} {position identifier next release : Usize} {capture : Capture}
      (located : level.nodes.val[cursor.node.val]? = some (.Captured entries))
      (read : inputAt input cursor.cursor.val = some (.Capture position))
      (entry : entries.val[position.val]? = some identifier)
      (retained : level.captures.val[identifier.val]? = some capture)
      (advanced : next.val = cursor.cursor.val + 1)
      (released : release.val = max cursor.release.val capture.release.val) :
      StepEdge level input cursor (.Continue ⟨capture.child, next, release⟩)

private theorem walk_step_refined (level : Level) (input : OccSharedPathInput) (cursor : WalkCursor)
    (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after, dependent_occurrence_shared.walk_step level input cursor meter = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (∀ next, result = .Ok (.Continue next) → after.remaining.val < meter.remaining.val) ∧
      (∀ walked, result = .Ok walked → StepEdge level input cursor walked) ∧
      after.work.spent.val ≤ meter.work.spent.val + 4 := by
  let post (result : core.result.Result Walked dependent_occurrence_shared.OccSharedError) (after : Meter) :=
    Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (∀ next, result = .Ok (.Continue next) → after.remaining.val < meter.remaining.val) ∧
      (∀ walked, result = .Ok walked → StepEdge level input cursor walked) ∧
      after.work.spent.val ≤ meter.work.spent.val + 4
  change ∃ result after, _ = ok (result, after) ∧ post result after
  by_cases empty : meter.remaining = 0#usize
  · refine ⟨.Err .Resource, meter, ?_, valid, Nat.le_refl _, rfl, ?_, ?_, by omega⟩
    · simp [dependent_occurrence_shared.walk_step, Cost.tick_resource meter .Node empty,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · intro next impossible
      cases impossible
    · intro walked impossible
      cases impossible
  · obtain ⟨nodeMeter, charged, nodeValid, spent, remaining⟩ :=
      Cost.tick_success meter .Node valid (by scalar_tac)
    have finish (result : core.result.Result Walked dependent_occurrence_shared.OccSharedError) (after : Meter)
        (returned : dependent_occurrence_shared.walk_step level input cursor meter = ok (result, after))
        (afterValid : Cost.Valid after) (bounded : after.remaining.val ≤ nodeMeter.remaining.val)
        (conserved : after.work.spent.val + after.remaining.val =
          nodeMeter.work.spent.val + nodeMeter.remaining.val)
        (work : after.work.spent.val ≤ nodeMeter.work.spent.val + 3)
        (meaning : ∀ walked, result = .Ok walked → StepEdge level input cursor walked) :
        ∃ result after, dependent_occurrence_shared.walk_step level input cursor meter =
          ok (result, after) ∧ post result after := by
      refine ⟨result, after, returned, afterValid, by omega, by omega, ?_, meaning, by omega⟩
      intro next _
      omega
    have nodeLess : nodeMeter.remaining.val ≤ nodeMeter.remaining.val := Nat.le_refl _
    cases located : level.nodes.val[cursor.node.val]? with
    | none =>
        apply finish (.Err .Path) nodeMeter _ nodeValid nodeLess rfl (by omega) (by intro walked impossible; cases impossible)
        simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
          core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, located,
          core.result.Result.Insts.CoreOpsTry.branch]
    | some node =>
        cases node with
        | Empty =>
            apply finish (.Err .Path) nodeMeter _ nodeValid nodeLess rfl (by omega) (by intro walked impossible; cases impossible)
            simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
              core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, located,
              core.result.Result.Insts.CoreOpsTry.branch]
        | Emit emitted slot =>
            obtain ⟨readResult, after, read, afterValid, readBound, cost, readMeaning⟩ :=
              read_input_total input cursor.cursor nodeMeter nodeValid
            have readWork := read_input_spent_bound input cursor.cursor nodeMeter after nodeValid readResult read
            cases readResult with
            | Err error =>
                apply finish (.Err error) after _ afterValid readBound cost (by omega) (by intro walked impossible; cases impossible)
                simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
                  core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                  located, read, core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
            | Ok tag =>
                cases tag with
                | Left | Right | Gate | Capture _ =>
                    apply finish (.Err .Path) after _ afterValid readBound cost (by omega) (by intro walked impossible; cases impossible)
                    simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
                      core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                      located, read, dependent_occurrence_shared.site_tag_equal,
                      core.result.Result.Insts.CoreOpsTry.branch]
                | Emit =>
                    obtain ⟨advanced, advance⟩ := successor_total cursor.cursor
                    cases advanced with
                    | Err error =>
                        apply finish (.Err error) after _ afterValid readBound cost (by omega) (by intro walked impossible; cases impossible)
                        simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
                          core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                          located, read, dependent_occurrence_shared.site_tag_equal, advance,
                          core.result.Result.Insts.CoreOpsTry.branch,
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                    | Ok next =>
                        obtain ⟨release, measured, releaseValue⟩ := max_release_total cursor.release emitted
                        apply finish (.Ok (.Done ⟨next, slot, release⟩)) after _ afterValid readBound cost
                          (by omega) (by intro walked same; cases same; exact .emitted located (readMeaning _ rfl) (successor_value _ _ advance) releaseValue)
                        simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
                          core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                          located, read, dependent_occurrence_shared.site_tag_equal, advance, measured,
                          core.result.Result.Insts.CoreOpsTry.branch]
        | Choice left right =>
            obtain ⟨readResult, after, read, afterValid, readBound, cost, readMeaning⟩ :=
              read_input_total input cursor.cursor nodeMeter nodeValid
            have readWork := read_input_spent_bound input cursor.cursor nodeMeter after nodeValid readResult read
            cases readResult with
            | Err error =>
                apply finish (.Err error) after _ afterValid readBound cost (by omega) (by intro walked impossible; cases impossible)
                simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
                  core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                  located, read, core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
            | Ok tag =>
                cases tag with
                | Gate | Capture _ | Emit =>
                    apply finish (.Err .Path) after _ afterValid readBound cost (by omega) (by intro walked impossible; cases impossible)
                    simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
                      core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                      located, read, core.result.Result.Insts.CoreOpsTry.branch]
                | Left =>
                    obtain ⟨advanced, advance⟩ := successor_total cursor.cursor
                    cases advanced with
                    | Err error =>
                        apply finish (.Err error) after _ afterValid readBound cost (by omega) (by intro walked impossible; cases impossible)
                        simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
                          core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                          located, read, advance, core.result.Result.Insts.CoreOpsTry.branch,
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                    | Ok next =>
                        apply finish (.Ok (.Continue ⟨left, next, cursor.release⟩)) after _ afterValid readBound cost
                          (by omega) (by intro walked same; cases same; exact .left located (readMeaning _ rfl) (successor_value _ _ advance))
                        simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
                          core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                          located, read, advance, core.result.Result.Insts.CoreOpsTry.branch]
                | Right =>
                    obtain ⟨advanced, advance⟩ := successor_total cursor.cursor
                    cases advanced with
                    | Err error =>
                        apply finish (.Err error) after _ afterValid readBound cost (by omega) (by intro walked impossible; cases impossible)
                        simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
                          core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                          located, read, advance, core.result.Result.Insts.CoreOpsTry.branch,
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                    | Ok next =>
                        apply finish (.Ok (.Continue ⟨right, next, cursor.release⟩)) after _ afterValid readBound cost
                          (by omega) (by intro walked same; cases same; exact .right located (readMeaning _ rfl) (successor_value _ _ advance))
                        simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
                          core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                          located, read, advance, core.result.Result.Insts.CoreOpsTry.branch]
        | Gate gated child =>
            obtain ⟨readResult, after, read, afterValid, readBound, cost, readMeaning⟩ :=
              read_input_total input cursor.cursor nodeMeter nodeValid
            have readWork := read_input_spent_bound input cursor.cursor nodeMeter after nodeValid readResult read
            cases readResult with
            | Err error =>
                apply finish (.Err error) after _ afterValid readBound cost (by omega) (by intro walked impossible; cases impossible)
                simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
                  core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                  located, read, core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
            | Ok tag =>
                cases tag with
                | Left | Right | Capture _ | Emit =>
                    apply finish (.Err .Path) after _ afterValid readBound cost (by omega) (by intro walked impossible; cases impossible)
                    simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
                      core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                      located, read, dependent_occurrence_shared.site_tag_equal,
                      core.result.Result.Insts.CoreOpsTry.branch]
                | Gate =>
                    obtain ⟨advanced, advance⟩ := successor_total cursor.cursor
                    cases advanced with
                    | Err error =>
                        apply finish (.Err error) after _ afterValid readBound cost (by omega) (by intro walked impossible; cases impossible)
                        simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
                          core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                          located, read, dependent_occurrence_shared.site_tag_equal, advance,
                          core.result.Result.Insts.CoreOpsTry.branch,
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                    | Ok next =>
                        obtain ⟨release, measured, releaseValue⟩ := max_release_total cursor.release gated
                        apply finish (.Ok (.Continue ⟨child, next, release⟩)) after _ afterValid readBound cost
                          (by omega) (by intro walked same; cases same; exact .gated located (readMeaning _ rfl) (successor_value _ _ advance) releaseValue)
                        simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
                          core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                          located, read, dependent_occurrence_shared.site_tag_equal, advance, measured,
                          core.result.Result.Insts.CoreOpsTry.branch]
        | Captured entries =>
            obtain ⟨readResult, after, read, afterValid, readBound, cost, readMeaning⟩ :=
              read_input_total input cursor.cursor nodeMeter nodeValid
            have readWork := read_input_spent_bound input cursor.cursor nodeMeter after nodeValid readResult read
            cases readResult with
            | Err error =>
                apply finish (.Err error) after _ afterValid readBound cost (by omega) (by intro walked impossible; cases impossible)
                simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
                  core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                  located, read, core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
            | Ok tag =>
                cases tag with
                | Left | Right | Gate | Emit =>
                    apply finish (.Err .Path) after _ afterValid readBound cost (by omega) (by intro walked impossible; cases impossible)
                    simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
                      core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                      located, read,
                      core.result.Result.Insts.CoreOpsTry.branch]
                | Capture position =>
                    obtain ⟨entryResult, entryMeter, entryTick, entryValid, entryBound⟩ :=
                      Cost.tick_total after .Table afterValid
                    have entryWork := tick_spent_bound after entryMeter .Table afterValid entryResult entryTick
                    obtain ⟨_, _, entryConserve, _, conserved⟩ := Cost.tick_conserves after .Table afterValid
                    rw [entryTick] at entryConserve
                    cases entryConserve
                    have entryCost := conserved.trans cost
                    have entryLimit : entryMeter.remaining.val ≤ nodeMeter.remaining.val := by omega
                    cases entryResult with
                    | Err error =>
                        apply finish (.Err error) entryMeter _ entryValid entryLimit entryCost (by omega) (by intro walked impossible; cases impossible)
                        simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
                          core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                          located, read, entryTick, core.result.Result.Insts.CoreOpsTry.branch,
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                    | Ok returnedUnit =>
                        cases entryLookup : entries.val[position.val]? with
                        | none =>
                            apply finish (.Err .Path) entryMeter _ entryValid entryLimit entryCost (by omega) (by intro walked impossible; cases impossible)
                            simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
                              core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                              located, read, entryTick, entryLookup, core.result.Result.Insts.CoreOpsTry.branch]
                        | some identifier =>
                            obtain ⟨captureResult, captureMeter, captureTick, captureValid, captureBound⟩ :=
                              Cost.tick_total entryMeter .Table entryValid
                            have captureWork := tick_spent_bound entryMeter captureMeter .Table entryValid captureResult captureTick
                            obtain ⟨_, _, captureConserve, _, conserved⟩ :=
                              Cost.tick_conserves entryMeter .Table entryValid
                            rw [captureTick] at captureConserve
                            cases captureConserve
                            have captureCost := conserved.trans entryCost
                            have captureLimit : captureMeter.remaining.val ≤ nodeMeter.remaining.val := by omega
                            cases captureResult with
                            | Err error =>
                                apply finish (.Err error) captureMeter _ captureValid captureLimit captureCost (by omega) (by intro walked impossible; cases impossible)
                                simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
                                  core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                                  located, read, entryTick, entryLookup, captureTick,
                                  core.result.Result.Insts.CoreOpsTry.branch,
                                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                            | Ok returnedUnit =>
                                cases captureLookup : level.captures.val[identifier.val]? with
                                | none =>
                                    apply finish (.Err .Path) captureMeter _ captureValid captureLimit captureCost (by omega) (by intro walked impossible; cases impossible)
                                    simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
                                      core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                                      located, read, entryTick, entryLookup, captureTick, captureLookup,
                                      core.result.Result.Insts.CoreOpsTry.branch]
                                | some capture =>
                                    obtain ⟨advanced, advance⟩ := successor_total cursor.cursor
                                    cases advanced with
                                    | Err error =>
                                        apply finish (.Err error) captureMeter _ captureValid captureLimit captureCost (by omega) (by intro walked impossible; cases impossible)
                                        simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
                                          core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                                          located, read, entryTick, entryLookup, captureTick, captureLookup, advance,
                                          core.result.Result.Insts.CoreOpsTry.branch,
                                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                                    | Ok next =>
                                        obtain ⟨release, measured, releaseValue⟩ := max_release_total cursor.release capture.release
                                        apply finish (.Ok (.Continue ⟨capture.child, next, release⟩)) captureMeter _
                                          captureValid captureLimit captureCost
                                          (by omega) (by intro walked same; cases same; exact .captured located (readMeaning _ rfl) entryLookup captureLookup (successor_value _ _ advance) releaseValue)
                                        simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
                                          core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                                          located, read, entryTick, entryLookup, captureTick, captureLookup, advance,
                                          measured, core.result.Result.Insts.CoreOpsTry.branch]

theorem walk_step_total (level : Level) (input : OccSharedPathInput) (cursor : WalkCursor)
    (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after, dependent_occurrence_shared.walk_step level input cursor meter = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (∀ next, result = .Ok (.Continue next) → after.remaining.val < meter.remaining.val) := by
  obtain ⟨result, after, returned, afterValid, bounded, cost, decreasing, _, _⟩ :=
    walk_step_refined level input cursor meter valid
  exact ⟨result, after, returned, afterValid, bounded, cost, decreasing⟩

/-- Every raw step, including malformed input and resource refusal, performs at most
four explicit charges: one node, one input tag and two captured-table reads. -/
theorem walk_step_accounted (level : Level) (input : OccSharedPathInput) (cursor : WalkCursor)
    (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after, dependent_occurrence_shared.walk_step level input cursor meter = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      after.work.spent.val ≤ meter.work.spent.val + 4 := by
  obtain ⟨result, after, returned, afterValid, bounded, conserved, _, _, work⟩ :=
    walk_step_refined level input cursor meter valid
  exact ⟨result, after, returned, afterValid, bounded, conserved, work⟩

private theorem StepEdge.progress {ctx : Context} {level : Level} {input : OccSharedPathInput}
    {cursor next : WalkCursor} (formed : (Maps.level level).Valid ctx)
    (edge : StepEdge level input cursor (.Continue next)) :
    next.node.val < cursor.node.val ∧ next.cursor.val = cursor.cursor.val + 1 := by
  cases edge with
  | left located _ advanced =>
      have node := formed.nodes cursor.node.val _ (by
        simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) located)
      exact ⟨node.1, advanced⟩
  | right located _ advanced =>
      have node := formed.nodes cursor.node.val _ (by
        simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) located)
      exact ⟨node.2, advanced⟩
  | gated located _ advanced _ =>
      have node := formed.nodes cursor.node.val _ (by
        simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) located)
      exact ⟨node, advanced⟩
  | @captured entries position identifier endCursor release capture located _ entry retained advanced _ =>
      have node := formed.nodes cursor.node.val _ (by
        simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) located)
      have member : identifier.val ∈ entries.val.map (·.val) :=
        List.mem_map.mpr ⟨identifier, List.mem_of_getElem? entry, rfl⟩
      obtain ⟨record, kept, rank⟩ := node identifier.val member
      have same : record = Maps.capture capture := Option.some.inj (kept.symm.trans (by
        simpa [Maps.level] using congrArg (Option.map Maps.capture) retained))
      subst record
      exact ⟨rank, advanced⟩

theorem walk_step_progress {ctx : Context} (level : Level) (input : OccSharedPathInput)
    (cursor next : WalkCursor) (meter after : Meter) (valid : Cost.Valid meter)
    (formed : (Maps.level level).Valid ctx)
    (returned : dependent_occurrence_shared.walk_step level input cursor meter =
      ok (.Ok (.Continue next), after)) :
    next.node.val < cursor.node.val ∧ next.cursor.val = cursor.cursor.val + 1 := by
  obtain ⟨result, final, actual, _, _, _, _, meaning, _⟩ :=
    walk_step_refined level input cursor meter valid
  have same := Result.ok.inj (returned.symm.trans actual)
  cases same
  exact StepEdge.progress formed (meaning _ rfl)

theorem walk_step_done {ctx : Context} (level : Level) (input : OccSharedPathInput)
    (cursor : WalkCursor) (parsed : Parsed) (meter after : Meter) (valid : Cost.Valid meter)
    (formed : (Maps.level level).Valid ctx)
    (returned : dependent_occurrence_shared.walk_step level input cursor meter =
      ok (.Ok (.Done parsed), after)) :
    ∃ emitted, level.nodes.val[cursor.node.val]? = some (.Emit emitted parsed.slot) ∧
      inputAt input cursor.cursor.val = some .Emit ∧
      parsed.slot.val < level.emissions.val.length ∧ parsed.end.val = cursor.cursor.val + 1 ∧
      parsed.release.val = max cursor.release.val emitted.val := by
  obtain ⟨result, final, actual, _, _, _, _, meaning, _⟩ :=
    walk_step_refined level input cursor meter valid
  have same := Result.ok.inj (returned.symm.trans actual)
  cases same
  cases meaning _ rfl with
  | emitted located read advanced released =>
      have node := formed.nodes cursor.node.val _ (by
        simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) located)
      exact ⟨_, located, read, by simpa [SharedSource.Node.Valid, Maps.level] using node, advanced, released⟩

theorem walk_site_loop_total (level : Level) (input : OccSharedPathInput) (meter : Meter)
    (cursor : WalkCursor) (valid : Cost.Valid meter) :
    ∃ result after, dependent_occurrence_shared.walk_site_loop level input meter cursor = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val := by
  have specification : dependent_occurrence_shared.walk_site_loop level input meter cursor ⦃ fun result =>
      Cost.Valid result.2 ∧ result.2.remaining.val ≤ meter.remaining.val ∧
        result.2.work.spent.val + result.2.remaining.val =
          meter.work.spent.val + meter.remaining.val ⦄ := by
    unfold dependent_occurrence_shared.walk_site_loop
    apply loop.spec_decr_nat
      (inv := fun (after, _) => Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
        after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val)
      (measure := fun (after, _) => after.remaining.val)
    · rintro ⟨current, position⟩ ⟨currentValid, currentBound, currentCost⟩
      obtain ⟨result, after, returned, afterValid, bounded, cost, decreases⟩ :=
        walk_step_total level input position current currentValid
      dsimp only
      rw [dependent_occurrence_shared.walk_site_loop.body, returned]
      cases result with
      | Err error =>
          simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
          change Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
            after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val
          exact ⟨afterValid, by omega, cost.trans currentCost⟩
      | Ok walked =>
          cases walked with
          | Done parsed =>
              simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
              change Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
                after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val
              exact ⟨afterValid, by omega, cost.trans currentCost⟩
          | Continue next =>
              simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
              change (Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
                after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val) ∧
                after.remaining.val < current.remaining.val
              exact ⟨⟨afterValid, by omega, cost.trans currentCost⟩, decreases next rfl⟩
    · exact ⟨valid, Nat.le_refl _, rfl⟩
  obtain ⟨⟨result, after⟩, returned, checked⟩ := spec_imp_exists specification
  exact ⟨result, after, returned, checked⟩

private inductive WalkTrace (level : Level) (input : OccSharedPathInput) :
    Meter → WalkCursor → core.result.Result Parsed dependent_occurrence_shared.OccSharedError → Meter → Prop
  | refused {meter cursor error after}
      (valid : Cost.Valid meter)
      (returned : dependent_occurrence_shared.walk_step level input cursor meter = ok (.Err error, after)) :
      WalkTrace level input meter cursor (.Err error) after
  | finished {meter cursor parsed after}
      (valid : Cost.Valid meter)
      (returned : dependent_occurrence_shared.walk_step level input cursor meter = ok (.Ok (.Done parsed), after)) :
      WalkTrace level input meter cursor (.Ok parsed) after
  | continued {meter cursor next intermediate result after}
      (valid : Cost.Valid meter)
      (returned : dependent_occurrence_shared.walk_step level input cursor meter =
        ok (.Ok (.Continue next), intermediate))
      (tail : WalkTrace level input intermediate next result after) :
      WalkTrace level input meter cursor result after

private theorem walk_site_loop_trace (level : Level) (input : OccSharedPathInput) (meter : Meter)
    (cursor : WalkCursor) (valid : Cost.Valid meter) :
    ∃ result after, dependent_occurrence_shared.walk_site_loop level input meter cursor = ok (result, after) ∧
      WalkTrace level input meter cursor result after ∧ Cost.Valid after := by
  have specification : dependent_occurrence_shared.walk_site_loop level input meter cursor ⦃ fun result =>
      WalkTrace level input meter cursor result.1 result.2 ∧ Cost.Valid result.2 ⦄ := by
    unfold dependent_occurrence_shared.walk_site_loop
    apply loop.spec_decr_nat
      (inv := fun (current, position) => Cost.Valid current ∧
        ∀ result after, WalkTrace level input current position result after →
          WalkTrace level input meter cursor result after)
      (measure := fun (current, _) => current.remaining.val)
    · rintro ⟨current, position⟩ ⟨currentValid, reaches⟩
      obtain ⟨result, after, returned, afterValid, _, _, decreases⟩ :=
        walk_step_total level input position current currentValid
      dsimp only
      rw [dependent_occurrence_shared.walk_site_loop.body, returned]
      cases result with
      | Err error =>
          simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
          change WalkTrace level input meter cursor (.Err error) after ∧ Cost.Valid after
          exact ⟨reaches _ _ (.refused currentValid returned), afterValid⟩
      | Ok walked =>
          cases walked with
          | Done parsed =>
              simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
              change WalkTrace level input meter cursor (.Ok parsed) after ∧ Cost.Valid after
              exact ⟨reaches _ _ (.finished currentValid returned), afterValid⟩
          | Continue next =>
              simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
              change (Cost.Valid after ∧ ∀ result final,
                WalkTrace level input after next result final →
                  WalkTrace level input meter cursor result final) ∧
                after.remaining.val < current.remaining.val
              refine ⟨⟨afterValid, ?_⟩, decreases next rfl⟩
              intro result final tail
              exact reaches result final (.continued currentValid returned tail)
    · exact ⟨valid, fun _ _ trace => trace⟩
  obtain ⟨⟨result, after⟩, returned, checked⟩ := spec_imp_exists specification
  exact ⟨result, after, returned, checked⟩

private theorem walk_step_edge (level : Level) (input : OccSharedPathInput) (cursor : WalkCursor)
    (meter after : Meter) (walked : Walked) (valid : Cost.Valid meter)
    (returned : dependent_occurrence_shared.walk_step level input cursor meter = ok (.Ok walked, after)) :
    StepEdge level input cursor walked := by
  obtain ⟨result, final, actual, _, _, _, _, meaning, _⟩ :=
    walk_step_refined level input cursor meter valid
  have same := Result.ok.inj (returned.symm.trans actual)
  cases same
  exact meaning _ rfl

private def ReadsWord (input : OccSharedPathInput) (start : Nat) (word : List SiteTag) : Prop :=
  ∀ index : Fin word.length, inputAt input (start + index.val) = some (word.get index)

private theorem ReadsWord.cons {input : OccSharedPathInput} {start next : Nat} {word : List SiteTag}
    (head : SiteTag) (first : inputAt input start = some head) (advanced : next = start + 1)
    (tail : ReadsWord input next word) : ReadsWord input start (head :: word) := by
  intro index
  rcases index with ⟨index, bound⟩
  cases index with
  | zero => simpa using first
  | succ index =>
      have inside : index < word.length := by simpa using Nat.lt_of_succ_lt_succ bound
      have retained := tail ⟨index, inside⟩
      simpa [advanced, Nat.add_assoc, Nat.add_comm 1 index] using retained

private theorem unfold_child {ctx : Context} (level : SharedSource.Level) (valid : level.Valid ctx)
    (parent child : Nat) (backward : child < parent) :
    level.unfold (child + 1) child = level.unfold parent child := by
  have retained := level.unfold_stable valid (child + 1) (parent - (child + 1)) child (by omega)
  have enough : child + 1 + (parent - (child + 1)) = parent := by omega
  simpa only [enough] using retained

private theorem WalkTrace.word {ctx : Context} {level : Level} {input : OccSharedPathInput}
    {meter after : Meter} {cursor : WalkCursor}
    {result : core.result.Result Parsed dependent_occurrence_shared.OccSharedError}
    (trace : WalkTrace level input meter cursor result after) (formed : (Maps.level level).Valid ctx) :
    ∀ parsed, result = .Ok parsed → ∃ word : List SiteTag,
      ReadsWord input cursor.cursor.val word ∧ parsed.end.val = cursor.cursor.val + word.length ∧
      ∃ slot : Fin (Maps.level level).emissions.length, slot.val = parsed.slot.val ∧
        ((Maps.level level).unfold (cursor.node.val + 1) cursor.node.val).parse
          (word.map Maps.siteTag) = some slot := by
  induction trace with
  | refused valid returned =>
      intro parsed impossible
      cases impossible
  | @finished meter cursor emittedParsed after valid returned =>
      intro parsed same
      cases same
      have edge := walk_step_edge _ _ _ _ _ _ valid returned
      cases edge with
      | @emitted emitted slot next release located read advanced released =>
          have retained : (Maps.level level).nodes[cursor.node.val]? =
              some (.emit emitted.val slot.val) := by
            simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) located
          have bounded := formed.nodes cursor.node.val _ retained
          change slot.val < (Maps.level level).emissions.length at bounded
          refine ⟨[.Emit], ?_, ?_, ⟨slot.val, bounded⟩, rfl, ?_⟩
          · intro index
            have zero : index.val = 0 := by have := index.isLt; simp only [List.length_singleton] at this; omega
            simpa [zero] using read
          · simpa using advanced
          · simp [SharedSource.Level.unfold, retained, bounded, SharedSource.Shape.parse, Maps.siteTag]
  | @continued meter cursor next intermediate result after valid returned tail ih =>
      intro parsed same
      obtain ⟨word, reads, endEq, slot, slotEq, parsedWord⟩ := ih parsed same
      have edge := walk_step_edge _ _ _ _ _ _ valid returned
      have progress := StepEdge.progress formed edge
      have stable := unfold_child (Maps.level level) formed cursor.node.val next.node.val progress.1
      rw [stable] at parsedWord
      cases edge with
      | left located read advanced =>
          refine ⟨.Left :: word, ReadsWord.cons _ read advanced reads, by simp only [List.length_cons]; omega,
            slot, slotEq, ?_⟩
          have retained := congrArg (Option.map Maps.node) located
          simp only [Option.map_some, Maps.node] at retained
          simpa [SharedSource.Level.unfold, Maps.level, retained, SharedSource.Shape.parse, Maps.siteTag]
            using parsedWord
      | right located read advanced =>
          refine ⟨.Right :: word, ReadsWord.cons _ read advanced reads, by simp only [List.length_cons]; omega,
            slot, slotEq, ?_⟩
          have retained := congrArg (Option.map Maps.node) located
          simp only [Option.map_some, Maps.node] at retained
          simpa [SharedSource.Level.unfold, Maps.level, retained, SharedSource.Shape.parse, Maps.siteTag]
            using parsedWord
      | gated located read advanced released =>
          refine ⟨.Gate :: word, ReadsWord.cons _ read advanced reads, by simp only [List.length_cons]; omega,
            slot, slotEq, ?_⟩
          have retained := congrArg (Option.map Maps.node) located
          simp only [Option.map_some, Maps.node] at retained
          simpa [SharedSource.Level.unfold, Maps.level, retained, SharedSource.Shape.parse, Maps.siteTag]
            using parsedWord
      | @captured entries position identifier nextCursor release capture located read entry kept advanced released =>
          refine ⟨.Capture position :: word, ReadsWord.cons _ read advanced reads,
            by simp only [List.length_cons]; omega, slot, slotEq, ?_⟩
          have retained := congrArg (Option.map Maps.node) located
          have captured := congrArg (Option.map Maps.capture) kept
          simp [SharedSource.Level.unfold, Maps.level, Maps.node, retained,
            SharedSource.Shape.parse, Maps.siteTag, entry, captured, Maps.capture]
          simpa only [Maps.level] using parsedWord

theorem walk_site_loop_sound {ctx : Context} (level : Level) (input : OccSharedPathInput)
    (meter after : Meter) (cursor : WalkCursor) (parsed : Parsed) (valid : Cost.Valid meter)
    (formed : (Maps.level level).Valid ctx)
    (returned : dependent_occurrence_shared.walk_site_loop level input meter cursor = ok (.Ok parsed, after)) :
    ∃ word : List SiteTag,
      (∀ index : Fin word.length,
        inputAt input (cursor.cursor.val + index.val) = some (word.get index)) ∧
      parsed.end.val = cursor.cursor.val + word.length ∧
      ∃ slot : Fin (Maps.level level).emissions.length, slot.val = parsed.slot.val ∧
        ((Maps.level level).unfold (cursor.node.val + 1) cursor.node.val).parse
          (word.map Maps.siteTag) = some slot := by
  obtain ⟨result, final, actual, trace, _⟩ := walk_site_loop_trace level input meter cursor valid
  have same := Result.ok.inj (returned.symm.trans actual)
  cases same
  exact trace.word formed parsed rfl

theorem walk_site_original_total (level : Level) (input : OccSharedPathInput) (start : Usize)
    (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after, dependent_occurrence_shared.walk_site level .Original input start meter = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val := by
  obtain ⟨result, after, returned, checked⟩ :=
    walk_site_loop_total level input meter ⟨level.base, start, 0#usize⟩ valid
  refine ⟨result, after, ?_, checked⟩
  simpa [dependent_occurrence_shared.walk_site, dependent_occurrence_shared.start_site,
    core.result.Result.Insts.CoreOpsTry.branch] using returned

theorem walk_site_original_sound {ctx : Context} (level : Level) (input : OccSharedPathInput)
    (start : Usize) (meter after : Meter) (parsed : Parsed) (valid : Cost.Valid meter)
    (formed : (Maps.level level).Valid ctx)
    (returned : dependent_occurrence_shared.walk_site level .Original input start meter = ok (.Ok parsed, after)) :
    ∃ word : List SiteTag,
      (∀ index : Fin word.length,
        inputAt input (start.val + index.val) = some (word.get index)) ∧
      parsed.end.val = start.val + word.length ∧
      ∃ slot : Fin (Maps.level level).emissions.length, slot.val = parsed.slot.val ∧
        ((Maps.level level).actualShape .original).parse (word.map Maps.siteTag) = some slot := by
  have called : dependent_occurrence_shared.walk_site_loop level input meter ⟨level.base, start, 0#usize⟩ =
      ok (.Ok parsed, after) := by
    simpa [dependent_occurrence_shared.walk_site, dependent_occurrence_shared.start_site,
      core.result.Result.Insts.CoreOpsTry.branch] using returned
  obtain ⟨word, reads, endEq, slot, slotEq, parsedWord⟩ :=
    walk_site_loop_sound level input meter after ⟨level.base, start, 0#usize⟩ parsed valid formed called
  refine ⟨word, reads, endEq, slot, slotEq, ?_⟩
  have stable := unfold_child (Maps.level level) formed (Maps.level level).nodes.length level.base.val formed.base
  change ((Maps.level level).unfold (Maps.level level).nodes.length level.base.val).parse
    (word.map Maps.siteTag) = some slot
  rw [← stable]
  exact parsedWord

theorem walk_site_original_word {ctx : Context} (level : Level) (word : alloc.vec.Vec SiteTag)
    (meter after : Meter) (parsed : Parsed) (valid : Cost.Valid meter)
    (formed : (Maps.level level).Valid ctx)
    (returned : dependent_occurrence_shared.walk_site level .Original (.Word word) 0#usize meter =
      ok (.Ok parsed, after)) (finished : parsed.end.val = word.val.length) :
    ∃ slot : Fin (Maps.level level).emissions.length, slot.val = parsed.slot.val ∧
      ((Maps.level level).actualShape .original).parse (word.val.map Maps.siteTag) = some slot := by
  obtain ⟨actual, reads, endEq, slot, slotEq, parsedWord⟩ :=
    walk_site_original_sound level (.Word word) 0#usize meter after parsed valid formed returned
  have length : word.val.length = actual.length := by simpa [finished] using endEq
  have equal : word.val = actual := by
    apply List.ext_getElem length
    intro index wordBound actualBound
    have same := reads ⟨index, actualBound⟩
    have located : word.val[index]? = some actual[index] := by
      simpa [inputAt] using same
    exact (List.getElem?_eq_some_iff.mp located).2
  refine ⟨slot, slotEq, ?_⟩
  rw [equal]
  exact parsedWord

theorem walk_site_original_site {ctx : Context} (level : Level) (input : OccSharedPathInput)
    (start : Usize) (meter after : Meter) (parsed : Parsed) (valid : Cost.Valid meter)
    (formed : (Maps.level level).Valid ctx)
    (returned : dependent_occurrence_shared.walk_site level .Original input start meter = ok (.Ok parsed, after)) :
    ∃ word : List SiteTag,
      (∀ index : Fin word.length,
        inputAt input (start.val + index.val) = some (word.get index)) ∧
      parsed.end.val = start.val + word.length ∧
      ∃ site : Scheduled.Site ((Maps.level level).actualCode .original),
        SharedSource.siteWord site = word.map Maps.siteTag ∧
        (((Maps.level level).actualShape .original).slot site).val = parsed.slot.val := by
  obtain ⟨word, reads, endEq, slot, slotEq, parsedWord⟩ :=
    walk_site_original_sound level input start meter after parsed valid formed returned
  obtain ⟨site, words, selected⟩ :=
    ((Maps.level level).actualShape .original).exists_site_of_parse _ slot parsedWord
  exact ⟨word, reads, endEq, site, words, (congrArg Fin.val selected).trans slotEq⟩

theorem walk_site_original_word_site {ctx : Context} (level : Level) (word : alloc.vec.Vec SiteTag)
    (meter after : Meter) (parsed : Parsed) (valid : Cost.Valid meter)
    (formed : (Maps.level level).Valid ctx)
    (returned : dependent_occurrence_shared.walk_site level .Original (.Word word) 0#usize meter =
      ok (.Ok parsed, after)) (finished : parsed.end.val = word.val.length) :
    ∃ site : Scheduled.Site ((Maps.level level).actualCode .original),
      SharedSource.siteWord site = word.val.map Maps.siteTag ∧
      (((Maps.level level).actualShape .original).slot site).val = parsed.slot.val := by
  obtain ⟨slot, slotEq, parsedWord⟩ := walk_site_original_word level word meter after parsed valid formed returned finished
  obtain ⟨site, words, selected⟩ :=
    ((Maps.level level).actualShape .original).exists_site_of_parse _ slot parsedWord
  exact ⟨site, words, (congrArg Fin.val selected).trans slotEq⟩

private theorem assoc_parts_refined (level : Level) (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after, dependent_occurrence_shared.assoc_parts level meter = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (∀ parts, result = .Ok parts → ∃ inner,
        level.nodes.val[level.base.val]? = some (.Choice inner parts.2.2) ∧
        level.nodes.val[inner.val]? = some (.Choice parts.1 parts.2.1)) ∧
      after.work.spent.val ≤ meter.work.spent.val + 2 := by
  let post (result : core.result.Result (Usize × Usize × Usize) dependent_occurrence_shared.OccSharedError)
      (after : Meter) :=
    Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (∀ parts, result = .Ok parts → ∃ inner,
        level.nodes.val[level.base.val]? = some (.Choice inner parts.2.2) ∧
        level.nodes.val[inner.val]? = some (.Choice parts.1 parts.2.1)) ∧
      after.work.spent.val ≤ meter.work.spent.val + 2
  change ∃ result after, _ = ok (result, after) ∧ post result after
  obtain ⟨firstResult, first, charged, firstValid, firstBound, firstCost, _⟩ :=
    Cost.tick_accounted meter .Table valid
  have firstWork := tick_spent_bound meter first .Table valid firstResult charged
  have finish (result : core.result.Result (Usize × Usize × Usize) dependent_occurrence_shared.OccSharedError)
      (after : Meter)
      (returned : dependent_occurrence_shared.assoc_parts level meter = ok (result, after))
      (afterValid : Cost.Valid after) (bounded : after.remaining.val ≤ first.remaining.val)
      (conserved : after.work.spent.val + after.remaining.val = first.work.spent.val + first.remaining.val)
      (work : after.work.spent.val ≤ first.work.spent.val + 1)
      (meaning : ∀ parts, result = .Ok parts → ∃ inner,
        level.nodes.val[level.base.val]? = some (.Choice inner parts.2.2) ∧
        level.nodes.val[inner.val]? = some (.Choice parts.1 parts.2.1)) :
      ∃ result after, dependent_occurrence_shared.assoc_parts level meter = ok (result, after) ∧ post result after :=
    ⟨result, after, returned, afterValid, by omega, by omega, meaning, by omega⟩
  cases firstResult with
  | Err error =>
      apply finish (.Err error) first _ firstValid (Nat.le_refl _) rfl
        (by omega) (by intro parts impossible; cases impossible)
      simp [dependent_occurrence_shared.assoc_parts, charged, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok acceptedUnit =>
      cases acceptedUnit
      cases located : level.nodes.val[level.base.val]? with
      | none =>
          apply finish (.Err .Path) first _ firstValid (Nat.le_refl _) rfl
            (by omega) (by intro parts impossible; cases impossible)
          simp [dependent_occurrence_shared.assoc_parts, charged, alloc.vec.Vec.deref,
            core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, located,
            core.result.Result.Insts.CoreOpsTry.branch]
      | some node =>
          cases node with
          | Empty | Emit _ _ | Gate _ _ | Captured _ =>
              apply finish (.Err .Path) first _ firstValid (Nat.le_refl _) rfl
                (by omega) (by intro parts impossible; cases impossible)
              simp [dependent_occurrence_shared.assoc_parts, charged, alloc.vec.Vec.deref,
                core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, located,
                core.result.Result.Insts.CoreOpsTry.branch]
          | Choice inner third =>
              obtain ⟨secondResult, after, secondCharge, afterValid, bounded, conserved, _⟩ :=
                Cost.tick_accounted first .Table firstValid
              have secondWork := tick_spent_bound first after .Table firstValid secondResult secondCharge
              cases secondResult with
              | Err error =>
                  apply finish (.Err error) after _ afterValid bounded conserved
                    (by omega) (by intro parts impossible; cases impossible)
                  simp [dependent_occurrence_shared.assoc_parts, charged, alloc.vec.Vec.deref,
                    core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, located,
                    secondCharge, core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
              | Ok acceptedUnit =>
                  cases acceptedUnit
                  cases kept : level.nodes.val[inner.val]? with
                  | none =>
                      apply finish (.Err .Path) after _ afterValid bounded conserved
                        (by omega) (by intro parts impossible; cases impossible)
                      simp [dependent_occurrence_shared.assoc_parts, charged, alloc.vec.Vec.deref,
                        core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                        located, secondCharge, kept, core.result.Result.Insts.CoreOpsTry.branch]
                  | some child =>
                      cases child with
                      | Empty | Emit _ _ | Gate _ _ | Captured _ =>
                          apply finish (.Err .Path) after _ afterValid bounded conserved
                            (by omega) (by intro parts impossible; cases impossible)
                          simp [dependent_occurrence_shared.assoc_parts, charged, alloc.vec.Vec.deref,
                            core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                            located, secondCharge, kept, core.result.Result.Insts.CoreOpsTry.branch]
                      | Choice first second =>
                          apply finish (.Ok (first, second, third)) after _ afterValid bounded conserved
                            (by omega) (by intro parts same; cases same; exact ⟨inner, located, kept⟩)
                          simp [dependent_occurrence_shared.assoc_parts, charged, alloc.vec.Vec.deref,
                            core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                            located, secondCharge, kept, core.result.Result.Insts.CoreOpsTry.branch]

theorem assoc_parts_total (level : Level) (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after, dependent_occurrence_shared.assoc_parts level meter = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (∀ parts, result = .Ok parts → ∃ inner,
        level.nodes.val[level.base.val]? = some (.Choice inner parts.2.2) ∧
        level.nodes.val[inner.val]? = some (.Choice parts.1 parts.2.1)) := by
  obtain ⟨result, after, returned, afterValid, bounded, conserved, meaning, _⟩ :=
    assoc_parts_refined level meter valid
  exact ⟨result, after, returned, afterValid, bounded, conserved, meaning⟩

/-- The two checked choice lookups perform at most two explicit table charges,
including malformed records and resource refusal. -/
theorem assoc_parts_accounted (level : Level) (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after, dependent_occurrence_shared.assoc_parts level meter = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      after.work.spent.val ≤ meter.work.spent.val + 2 := by
  obtain ⟨result, after, returned, afterValid, bounded, conserved, _, work⟩ :=
    assoc_parts_refined level meter valid
  exact ⟨result, after, returned, afterValid, bounded, conserved, work⟩

private inductive StartEdge (level : Level) (input : OccSharedPathInput) (start : Usize) : Menu → WalkCursor → Prop
  | original : StartEdge level input start .Original ⟨level.base, start, 0#usize⟩
  | assocLeft {first second third inner next : Usize}
      (outer : level.nodes.val[level.base.val]? = some (.Choice inner third))
      (inside : level.nodes.val[inner.val]? = some (.Choice first second))
      (read : inputAt input start.val = some .Left)
      (advanced : next.val = start.val + 1) :
      StartEdge level input start .HeadAssoc ⟨first, next, 0#usize⟩
  | assocMiddle {first second third inner middle next : Usize}
      (outer : level.nodes.val[level.base.val]? = some (.Choice inner third))
      (inside : level.nodes.val[inner.val]? = some (.Choice first second))
      (readFirst : inputAt input start.val = some .Right)
      (advancedFirst : middle.val = start.val + 1)
      (readSecond : inputAt input middle.val = some .Left)
      (advancedSecond : next.val = middle.val + 1) :
      StartEdge level input start .HeadAssoc ⟨second, next, 0#usize⟩
  | assocRight {first second third inner middle next : Usize}
      (outer : level.nodes.val[level.base.val]? = some (.Choice inner third))
      (inside : level.nodes.val[inner.val]? = some (.Choice first second))
      (readFirst : inputAt input start.val = some .Right)
      (advancedFirst : middle.val = start.val + 1)
      (readSecond : inputAt input middle.val = some .Right)
      (advancedSecond : next.val = middle.val + 1) :
      StartEdge level input start .HeadAssoc ⟨third, next, 0#usize⟩
  | swapFirst {entries : alloc.vec.Vec Usize} {identifier next : Usize} {capture : Capture}
      (outer : level.nodes.val[level.base.val]? = some (.Captured entries))
      (count : entries.val.length = 2)
      (read : inputAt input start.val = some (.Capture 0#usize))
      (entry : entries.val[1]? = some identifier)
      (kept : level.captures.val[identifier.val]? = some capture)
      (advanced : next.val = start.val + 1) :
      StartEdge level input start .SwapCapturedPair ⟨capture.child, next, capture.release⟩
  | swapSecond {entries : alloc.vec.Vec Usize} {identifier next : Usize} {capture : Capture}
      (outer : level.nodes.val[level.base.val]? = some (.Captured entries))
      (count : entries.val.length = 2)
      (read : inputAt input start.val = some (.Capture 1#usize))
      (entry : entries.val[0]? = some identifier)
      (kept : level.captures.val[identifier.val]? = some capture)
      (advanced : next.val = start.val + 1) :
      StartEdge level input start .SwapCapturedPair ⟨capture.child, next, capture.release⟩

private theorem start_assoc_refined (level : Level) (input : OccSharedPathInput) (start : Usize)
    (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after, dependent_occurrence_shared.start_site level .HeadAssoc input start meter = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (∀ cursor, result = .Ok cursor → StartEdge level input start .HeadAssoc cursor) ∧
      after.work.spent.val ≤ meter.work.spent.val + 6 := by
  have finish (result : core.result.Result WalkCursor dependent_occurrence_shared.OccSharedError)
      (after : Meter) (afterValid : Cost.Valid after) (bounded : after.remaining.val ≤ meter.remaining.val)
      (conserved : after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val)
      (work : after.work.spent.val ≤ meter.work.spent.val + 6)
      (meaning : ∀ cursor, result = .Ok cursor → StartEdge level input start .HeadAssoc cursor)
      (returned : dependent_occurrence_shared.start_site level .HeadAssoc input start meter = ok (result, after)) :
      ∃ result after, dependent_occurrence_shared.start_site level .HeadAssoc input start meter = ok (result, after) ∧
        Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
        after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
        (∀ cursor, result = .Ok cursor → StartEdge level input start .HeadAssoc cursor) ∧
        after.work.spent.val ≤ meter.work.spent.val + 6 :=
    ⟨result, after, returned, afterValid, bounded, conserved, meaning, work⟩
  obtain ⟨partsResult, partsMeter, partsCall, partsValid, partsBound, partsCost, partsMeaning, partsWork⟩ :=
    assoc_parts_refined level meter valid
  cases partsResult with
  | Err error =>
      apply finish (.Err error) partsMeter partsValid partsBound partsCost
        (by omega) (by intro cursor impossible; cases impossible)
      simp [dependent_occurrence_shared.start_site, partsCall, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok parts =>
      rcases parts with ⟨first, second, third⟩
      obtain ⟨inner, outer, inside⟩ := partsMeaning _ rfl
      obtain ⟨nodeResult, nodeMeter, charged, nodeValid, nodeBound, nodeCost, _⟩ :=
        Cost.tick_accounted partsMeter .Node partsValid
      have nodeWork := tick_spent_bound partsMeter nodeMeter .Node partsValid nodeResult charged
      cases nodeResult with
      | Err error =>
          apply finish (.Err error) nodeMeter nodeValid (by omega) (by omega)
            (by omega) (by intro cursor impossible; cases impossible)
          simp [dependent_occurrence_shared.start_site, partsCall, charged,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      | Ok acceptedUnit =>
          cases acceptedUnit
          obtain ⟨readResult, readMeter, readCall, readValid, readBound, readCost, readMeaning⟩ :=
            read_input_total input start nodeMeter nodeValid
          have readWork := read_input_spent_bound input start nodeMeter readMeter nodeValid readResult readCall
          cases readResult with
          | Err error =>
              apply finish (.Err error) readMeter readValid (by omega) (by omega)
                (by omega) (by intro cursor impossible; cases impossible)
              simp [dependent_occurrence_shared.start_site, partsCall, charged, readCall,
                core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
          | Ok tag =>
              cases tag with
              | Gate | Capture _ | Emit =>
                  apply finish (.Err .Path) readMeter readValid (by omega) (by omega)
                    (by omega) (by intro cursor impossible; cases impossible)
                  simp [dependent_occurrence_shared.start_site, partsCall, charged, readCall,
                    core.result.Result.Insts.CoreOpsTry.branch]
              | Left =>
                  obtain ⟨advanceResult, advanced⟩ := successor_total start
                  cases advanceResult with
                  | Err error =>
                      apply finish (.Err error) readMeter readValid (by omega) (by omega)
                        (by omega) (by intro cursor impossible; cases impossible)
                      simp [dependent_occurrence_shared.start_site, partsCall, charged, readCall, advanced,
                        core.result.Result.Insts.CoreOpsTry.branch,
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                  | Ok next =>
                      apply finish (.Ok ⟨first, next, 0#usize⟩) readMeter readValid (by omega) (by omega)
                        (by omega) (by intro cursor same; cases same; exact .assocLeft outer inside (readMeaning _ rfl) (successor_value _ _ advanced))
                      simp [dependent_occurrence_shared.start_site, partsCall, charged, readCall, advanced,
                        core.result.Result.Insts.CoreOpsTry.branch]
              | Right =>
                  obtain ⟨advanceResult, advanced⟩ := successor_total start
                  cases advanceResult with
                  | Err error =>
                      apply finish (.Err error) readMeter readValid (by omega) (by omega)
                        (by omega) (by intro cursor impossible; cases impossible)
                      simp [dependent_occurrence_shared.start_site, partsCall, charged, readCall, advanced,
                        core.result.Result.Insts.CoreOpsTry.branch,
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                  | Ok middle =>
                      obtain ⟨secondResult, secondMeter, secondCharged, secondValid, secondBound, secondCost, _⟩ :=
                        Cost.tick_accounted readMeter .Node readValid
                      have secondWork := tick_spent_bound readMeter secondMeter .Node readValid secondResult secondCharged
                      cases secondResult with
                      | Err error =>
                          apply finish (.Err error) secondMeter secondValid (by omega) (by omega)
                            (by omega) (by intro cursor impossible; cases impossible)
                          simp [dependent_occurrence_shared.start_site, partsCall, charged, readCall, advanced,
                            secondCharged, core.result.Result.Insts.CoreOpsTry.branch,
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                      | Ok acceptedUnit =>
                          cases acceptedUnit
                          obtain ⟨tailResult, after, tailCall, afterValid, tailBound, tailCost, tailMeaning⟩ :=
                            read_input_total input middle secondMeter secondValid
                          have tailWork := read_input_spent_bound input middle secondMeter after secondValid tailResult tailCall
                          cases tailResult with
                          | Err error =>
                              apply finish (.Err error) after afterValid (by omega) (by omega)
                                (by omega) (by intro cursor impossible; cases impossible)
                              simp [dependent_occurrence_shared.start_site, partsCall, charged, readCall, advanced,
                                secondCharged, tailCall, core.result.Result.Insts.CoreOpsTry.branch,
                                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                          | Ok tag =>
                              cases tag with
                              | Gate | Capture _ | Emit =>
                                  apply finish (.Err .Path) after afterValid (by omega) (by omega)
                                    (by omega) (by intro cursor impossible; cases impossible)
                                  simp [dependent_occurrence_shared.start_site, partsCall, charged, readCall, advanced,
                                    secondCharged, tailCall, core.result.Result.Insts.CoreOpsTry.branch]
                              | Left =>
                                  obtain ⟨nextResult, nextCall⟩ := successor_total middle
                                  cases nextResult with
                                  | Err error =>
                                      apply finish (.Err error) after afterValid (by omega) (by omega)
                                        (by omega) (by intro cursor impossible; cases impossible)
                                      simp [dependent_occurrence_shared.start_site, partsCall, charged, readCall, advanced,
                                        secondCharged, tailCall, nextCall, core.result.Result.Insts.CoreOpsTry.branch,
                                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                                  | Ok next =>
                                      apply finish (.Ok ⟨second, next, 0#usize⟩) after afterValid (by omega) (by omega)
                                        (by omega) (by
                                          intro cursor same
                                          cases same
                                          exact .assocMiddle outer inside (readMeaning _ rfl)
                                            (successor_value _ _ advanced) (tailMeaning _ rfl) (successor_value _ _ nextCall))
                                      simp [dependent_occurrence_shared.start_site, partsCall, charged, readCall, advanced,
                                        secondCharged, tailCall, nextCall, core.result.Result.Insts.CoreOpsTry.branch]
                              | Right =>
                                  obtain ⟨nextResult, nextCall⟩ := successor_total middle
                                  cases nextResult with
                                  | Err error =>
                                      apply finish (.Err error) after afterValid (by omega) (by omega)
                                        (by omega) (by intro cursor impossible; cases impossible)
                                      simp [dependent_occurrence_shared.start_site, partsCall, charged, readCall, advanced,
                                        secondCharged, tailCall, nextCall, core.result.Result.Insts.CoreOpsTry.branch,
                                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                                  | Ok next =>
                                      apply finish (.Ok ⟨third, next, 0#usize⟩) after afterValid (by omega) (by omega)
                                        (by omega) (by
                                          intro cursor same
                                          cases same
                                          exact .assocRight outer inside (readMeaning _ rfl)
                                            (successor_value _ _ advanced) (tailMeaning _ rfl) (successor_value _ _ nextCall))
                                      simp [dependent_occurrence_shared.start_site, partsCall, charged, readCall, advanced,
                                        secondCharged, tailCall, nextCall, core.result.Result.Insts.CoreOpsTry.branch]

private theorem assoc_shape {ctx : Context} (level : SharedSource.Level) (formed : level.Valid ctx)
    (first second third inner : Nat)
    (outer : level.nodes[level.base]? = some (.choice inner third))
    (inside : level.nodes[inner]? = some (.choice first second)) :
    level.actualShape .headAssoc =
      .choice (level.unfold (first + 1) first)
        (.choice (level.unfold (second + 1) second) (level.unfold (third + 1) third)) := by
  have outerRanks := formed.nodes level.base _ outer
  change inner < level.base ∧ third < level.base at outerRanks
  have innerRanks := formed.nodes inner _ inside
  change first < inner ∧ second < inner at innerRanks
  have baseStable := unfold_child level formed level.nodes.length level.base formed.base
  have innerStable := unfold_child level formed level.base inner outerRanks.1
  rw [SharedSource.Level.actualShape, SharedSource.Level.shape, ← baseStable]
  simp only [SharedSource.Level.unfold, outer]
  rw [← innerStable]
  simp only [SharedSource.Level.unfold, inside, SharedSource.Shape.present, SharedSource.Shape.reassociate]
  rw [← unfold_child level formed inner first innerRanks.1,
    ← unfold_child level formed inner second innerRanks.2,
    ← unfold_child level formed level.base third outerRanks.2]
  rfl

private theorem start_swap_refined (level : Level) (input : OccSharedPathInput) (start : Usize)
    (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after, dependent_occurrence_shared.start_site level .SwapCapturedPair input start meter = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (∀ cursor, result = .Ok cursor → StartEdge level input start .SwapCapturedPair cursor) ∧
      after.work.spent.val ≤ meter.work.spent.val + 6 := by
  have finish (result : core.result.Result WalkCursor dependent_occurrence_shared.OccSharedError)
      (after : Meter) (afterValid : Cost.Valid after) (bounded : after.remaining.val ≤ meter.remaining.val)
      (conserved : after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val)
      (work : after.work.spent.val ≤ meter.work.spent.val + 6)
      (meaning : ∀ cursor, result = .Ok cursor → StartEdge level input start .SwapCapturedPair cursor)
      (returned : dependent_occurrence_shared.start_site level .SwapCapturedPair input start meter = ok (result, after)) :
      ∃ result after, dependent_occurrence_shared.start_site level .SwapCapturedPair input start meter = ok (result, after) ∧
        Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
        after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
        (∀ cursor, result = .Ok cursor → StartEdge level input start .SwapCapturedPair cursor) ∧
        after.work.spent.val ≤ meter.work.spent.val + 6 :=
    ⟨result, after, returned, afterValid, bounded, conserved, meaning, work⟩
  obtain ⟨nodeResult, nodeMeter, charged, nodeValid, nodeBound, nodeCost, _⟩ :=
    Cost.tick_accounted meter .Node valid
  have nodeWork := tick_spent_bound meter nodeMeter .Node valid nodeResult charged
  cases nodeResult with
  | Err error =>
      apply finish (.Err error) nodeMeter nodeValid nodeBound nodeCost
        (by omega) (by intro cursor impossible; cases impossible)
      simp [dependent_occurrence_shared.start_site, charged, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok acceptedUnit =>
      cases acceptedUnit
      cases located : level.nodes.val[level.base.val]? with
      | none =>
          apply finish (.Err .Path) nodeMeter nodeValid nodeBound nodeCost
            (by omega) (by intro cursor impossible; cases impossible)
          simp [dependent_occurrence_shared.start_site, charged, alloc.vec.Vec.deref, core.slice.Slice.get,
            core.slice.index.Usize.get, Slice.getElem?_Usize_eq, located, core.result.Result.Insts.CoreOpsTry.branch]
      | some node =>
          cases node with
          | Empty | Emit _ _ | Choice _ _ | Gate _ _ =>
              apply finish (.Err .Path) nodeMeter nodeValid nodeBound nodeCost
                (by omega) (by intro cursor impossible; cases impossible)
              simp [dependent_occurrence_shared.start_site, charged, alloc.vec.Vec.deref, core.slice.Slice.get,
                core.slice.index.Usize.get, Slice.getElem?_Usize_eq, located, core.result.Result.Insts.CoreOpsTry.branch]
          | Captured entries =>
              by_cases count : alloc.vec.Vec.len entries = 2#usize
              · have countNat : entries.val.length = 2 := by
                  simpa using congrArg (fun value : Usize => value.val) count
                obtain ⟨readResult, readMeter, readCall, readValid, readBound, readCost, readMeaning⟩ :=
                  read_input_total input start nodeMeter nodeValid
                have readWork := read_input_spent_bound input start nodeMeter readMeter nodeValid readResult readCall
                cases readResult with
                | Err error =>
                    apply finish (.Err error) readMeter readValid (by omega) (by omega)
                      (by omega) (by intro cursor impossible; cases impossible)
                    simp [dependent_occurrence_shared.start_site, charged, alloc.vec.Vec.deref, core.slice.Slice.get,
                      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, located, count, readCall,
                      core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                | Ok tag =>
                    cases tag with
                    | Left | Right | Gate | Emit =>
                        apply finish (.Err .Path) readMeter readValid (by omega) (by omega)
                          (by omega) (by intro cursor impossible; cases impossible)
                        simp [dependent_occurrence_shared.start_site, charged, alloc.vec.Vec.deref, core.slice.Slice.get,
                          core.slice.index.Usize.get, Slice.getElem?_Usize_eq, located, count, readCall,
                          core.result.Result.Insts.CoreOpsTry.branch]
                    | Capture position =>
                        have selected (first : Bool) (same : position = if first then 0#usize else 1#usize) :
                            ∃ result after, dependent_occurrence_shared.start_site level .SwapCapturedPair input start meter =
                              ok (result, after) ∧ Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
                              after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
                              (∀ cursor, result = .Ok cursor → StartEdge level input start .SwapCapturedPair cursor) ∧
                              after.work.spent.val ≤ meter.work.spent.val + 6 := by
                          subst position
                          let chosen : Usize := if first then 1#usize else 0#usize
                          obtain ⟨tableResult, tableMeter, tableCall, tableValid, tableBound, tableCost, _⟩ :=
                            Cost.tick_accounted readMeter .Table readValid
                          have tableWork := tick_spent_bound readMeter tableMeter .Table readValid tableResult tableCall
                          cases tableResult with
                          | Err error =>
                              apply finish (.Err error) tableMeter tableValid (by omega) (by omega)
                                (by omega) (by intro cursor impossible; cases impossible)
                              cases first <;>
                                simp [dependent_occurrence_shared.start_site, charged, alloc.vec.Vec.deref,
                                  core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                                  located, count, readCall, tableCall, core.result.Result.Insts.CoreOpsTry.branch,
                                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                          | Ok acceptedUnit =>
                              cases acceptedUnit
                              cases entry : entries.val[chosen.val]? with
                              | none =>
                                  have bound : chosen.val < entries.val.length := by
                                    cases first <;> simp [chosen, countNat]
                                  have present : entries.val[chosen.val]? = some entries.val[chosen.val] := by simp [bound]
                                  rw [entry] at present
                                  cases present
                              | some identifier =>
                                  obtain ⟨captureResult, after, captureCall, afterValid, captureBound, captureCost, _⟩ :=
                                    Cost.tick_accounted tableMeter .Table tableValid
                                  have captureWork := tick_spent_bound tableMeter after .Table tableValid captureResult captureCall
                                  cases captureResult with
                                  | Err error =>
                                      apply finish (.Err error) after afterValid (by omega) (by omega)
                                        (by omega) (by intro cursor impossible; cases impossible)
                                      cases first <;>
                                        simp [chosen] at entry <;>
                                        simp [dependent_occurrence_shared.start_site, charged, alloc.vec.Vec.deref,
                                          core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                                          located, count, readCall, tableCall, entry, captureCall,
                                          core.result.Result.Insts.CoreOpsTry.branch,
                                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                                  | Ok acceptedUnit =>
                                      cases acceptedUnit
                                      cases kept : level.captures.val[identifier.val]? with
                                      | none =>
                                          apply finish (.Err .Path) after afterValid (by omega) (by omega)
                                            (by omega) (by intro cursor impossible; cases impossible)
                                          cases first <;>
                                            simp [chosen] at entry <;>
                                            simp [dependent_occurrence_shared.start_site, charged, alloc.vec.Vec.deref,
                                              core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                                              located, count, readCall, tableCall, entry, captureCall, kept,
                                              core.result.Result.Insts.CoreOpsTry.branch]
                                      | some capture =>
                                          obtain ⟨advanceResult, advanced⟩ := successor_total start
                                          cases advanceResult with
                                          | Err error =>
                                              apply finish (.Err error) after afterValid (by omega) (by omega)
                                                (by omega) (by intro cursor impossible; cases impossible)
                                              cases first <;>
                                                simp [chosen] at entry <;>
                                                simp [dependent_occurrence_shared.start_site, charged, alloc.vec.Vec.deref,
                                                  core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                                                  located, count, readCall, tableCall, entry, captureCall, kept, advanced,
                                                  core.result.Result.Insts.CoreOpsTry.branch,
                                                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                                          | Ok next =>
                                              apply finish (.Ok ⟨capture.child, next, capture.release⟩) after afterValid (by omega) (by omega)
                                                (by omega) (by
                                                  intro cursor same
                                                  cases same
                                                  cases first
                                                  · exact .swapSecond located countNat (readMeaning _ rfl) entry kept
                                                      (successor_value _ _ advanced)
                                                  · exact .swapFirst located countNat (readMeaning _ rfl) entry kept
                                                      (successor_value _ _ advanced))
                                              cases first <;>
                                                simp [chosen] at entry <;>
                                                simp [dependent_occurrence_shared.start_site, charged, alloc.vec.Vec.deref,
                                                  core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                                                  located, count, readCall, tableCall, entry, captureCall, kept, advanced,
                                                  core.result.Result.Insts.CoreOpsTry.branch]
                        by_cases first : position.val = 0
                        · apply selected true
                          scalar_tac
                        · by_cases second : position.val = 1
                          · apply selected false
                            scalar_tac
                          · apply finish (.Err .Path) readMeter readValid (by omega) (by omega)
                              (by omega) (by intro cursor impossible; cases impossible)
                            simp [dependent_occurrence_shared.start_site, charged, alloc.vec.Vec.deref,
                              core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                              located, count, readCall, core.result.Result.Insts.CoreOpsTry.branch]
              · apply finish (.Err .Path) nodeMeter nodeValid nodeBound nodeCost
                  (by omega) (by intro cursor impossible; cases impossible)
                simp [dependent_occurrence_shared.start_site, charged, alloc.vec.Vec.deref, core.slice.Slice.get,
                  core.slice.index.Usize.get, Slice.getElem?_Usize_eq, located, count, core.result.Result.Insts.CoreOpsTry.branch]

private theorem start_site_refined (level : Level) (menu : Menu) (input : OccSharedPathInput) (start : Usize)
    (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after, dependent_occurrence_shared.start_site level menu input start meter = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (∀ cursor, result = .Ok cursor → StartEdge level input start menu cursor) ∧
      after.work.spent.val ≤ meter.work.spent.val + 6 := by
  cases menu with
  | Original =>
      exact ⟨.Ok ⟨level.base, start, 0#usize⟩, meter, rfl, valid, Nat.le_refl _, rfl,
        (by intro cursor same; cases same; exact .original), by omega⟩
  | HeadAssoc => exact start_assoc_refined level input start meter valid
  | SwapCapturedPair => exact start_swap_refined level input start meter valid

theorem start_site_total (level : Level) (menu : Menu) (input : OccSharedPathInput) (start : Usize)
    (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after, dependent_occurrence_shared.start_site level menu input start meter = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val := by
  obtain ⟨result, after, returned, afterValid, bounded, conserved, _, _⟩ :=
    start_site_refined level menu input start meter valid
  exact ⟨result, after, returned, afterValid, bounded, conserved⟩

/-- A raw menu start performs at most six explicit charges. This includes every
malformed-input and refused prefix, with zero initialization or encoding work. -/
theorem start_site_accounted (level : Level) (menu : Menu) (input : OccSharedPathInput) (start : Usize)
    (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after, dependent_occurrence_shared.start_site level menu input start meter = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      after.work.spent.val ≤ meter.work.spent.val + 6 := by
  obtain ⟨result, after, returned, afterValid, bounded, conserved, _, work⟩ :=
    start_site_refined level menu input start meter valid
  exact ⟨result, after, returned, afterValid, bounded, conserved, work⟩

private theorem StartEdge.node_bound {ctx : Context} {level : Level} {input : OccSharedPathInput}
    {start : Usize} {menu : Menu} {cursor : WalkCursor} (formed : (Maps.level level).Valid ctx)
    (edge : StartEdge level input start menu cursor) : cursor.node.val < level.nodes.val.length := by
  have base : level.base.val < level.nodes.val.length := by simpa [Maps.level] using formed.base
  cases edge with
  | original => exact base
  | assocLeft outer inside _ _ =>
      have outerRanks := formed.nodes level.base.val _ (by
        simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) outer)
      have insideRanks := formed.nodes _ _ (by
        simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) inside)
      change _ < level.base.val ∧ _ < level.base.val at outerRanks
      change _ < _ ∧ _ < _ at insideRanks
      exact Nat.lt_trans insideRanks.1 (Nat.lt_trans outerRanks.1 base)
  | assocMiddle outer inside _ _ _ _ =>
      have outerRanks := formed.nodes level.base.val _ (by
        simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) outer)
      have insideRanks := formed.nodes _ _ (by
        simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) inside)
      change _ < level.base.val ∧ _ < level.base.val at outerRanks
      change _ < _ ∧ _ < _ at insideRanks
      exact Nat.lt_trans insideRanks.2 (Nat.lt_trans outerRanks.1 base)
  | assocRight outer _ _ _ _ _ =>
      have ranks := formed.nodes level.base.val _ (by
        simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) outer)
      change _ < level.base.val ∧ _ < level.base.val at ranks
      exact Nat.lt_trans ranks.2 base
  | @swapFirst entries identifier next capture _ _ _ _ kept _
  | @swapSecond entries identifier next capture _ _ _ _ kept _ =>
      have mapped : Maps.capture capture ∈ (Maps.level level).captures :=
        List.mem_map.mpr ⟨capture, List.mem_of_getElem? kept, rfl⟩
      have child := formed.captures _ mapped
      simpa [Maps.level, Maps.capture] using child

/-- Formation and the actual successful start determine a stored bounded node;
no separate successful-menu or unfolded-environment premise is required. -/
theorem start_site_node_bound {ctx : Context} (level : Level) (menu : Menu) (input : OccSharedPathInput)
    (start : Usize) (cursor : WalkCursor) (meter after : Meter) (valid : Cost.Valid meter)
    (formed : (Maps.level level).Valid ctx)
    (returned : dependent_occurrence_shared.start_site level menu input start meter = ok (.Ok cursor, after)) :
    cursor.node.val < level.nodes.val.length := by
  obtain ⟨result, final, actual, _, _, _, meaning, _⟩ := start_site_refined level menu input start meter valid
  have same := Result.ok.inj (returned.symm.trans actual)
  cases same
  exact StartEdge.node_bound formed (meaning _ rfl)

theorem walk_site_total (level : Level) (menu : Menu) (input : OccSharedPathInput) (start : Usize)
    (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after, dependent_occurrence_shared.walk_site level menu input start meter = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val := by
  obtain ⟨startResult, middle, started, middleValid, middleBound, middleCost⟩ :=
    start_site_total level menu input start meter valid
  cases startResult with
  | Err error =>
      refine ⟨.Err error, middle, ?_, middleValid, middleBound, middleCost⟩
      simp [dependent_occurrence_shared.walk_site, started, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok cursor =>
      obtain ⟨result, after, walked, afterValid, bounded, conserved⟩ :=
        walk_site_loop_total level input middle cursor middleValid
      refine ⟨result, after, ?_, afterValid, by omega, by omega⟩
      simp [dependent_occurrence_shared.walk_site, started, walked, core.result.Result.Insts.CoreOpsTry.branch]

theorem walk_site_loop_bounded {ctx : Context} (level : Level) (input : OccSharedPathInput)
    (before : Meter) (cursor : WalkCursor) (valid : Cost.Valid before)
    (formed : (Maps.level level).Valid ctx) :
    ∃ result after, dependent_occurrence_shared.walk_site_loop level input before cursor = ok (result, after) ∧
      Cost.Valid after ∧ after.work.spent.val ≤ before.work.spent.val + 4 * (cursor.node.val + 1) := by
  have specification : dependent_occurrence_shared.walk_site_loop level input before cursor ⦃ fun result =>
      Cost.Valid result.2 ∧ result.2.work.spent.val ≤ before.work.spent.val + 4 * (cursor.node.val + 1) ⦄ := by
    unfold dependent_occurrence_shared.walk_site_loop
    apply loop.spec_decr_nat
      (inv := fun (current, position) => Cost.Valid current ∧
        current.work.spent.val + 4 * (position.node.val + 1) ≤
          before.work.spent.val + 4 * (cursor.node.val + 1))
      (measure := fun (_, position) => position.node.val)
    · rintro ⟨current, position⟩ ⟨currentValid, currentWork⟩
      obtain ⟨result, after, returned, afterValid, _, _, spent⟩ :=
        walk_step_accounted level input position current currentValid
      dsimp only
      rw [dependent_occurrence_shared.walk_site_loop.body, returned]
      cases result with
      | Err error =>
          simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
          change Cost.Valid after ∧ after.work.spent.val ≤ before.work.spent.val + 4 * (cursor.node.val + 1)
          exact ⟨afterValid, by omega⟩
      | Ok walked =>
          cases walked with
          | Done parsed =>
              simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
              change Cost.Valid after ∧ after.work.spent.val ≤ before.work.spent.val + 4 * (cursor.node.val + 1)
              exact ⟨afterValid, by omega⟩
          | Continue next =>
              have progress := walk_step_progress level input position next current after
                currentValid formed returned
              simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
              change (Cost.Valid after ∧ after.work.spent.val + 4 * (next.node.val + 1) ≤
                before.work.spent.val + 4 * (cursor.node.val + 1)) ∧ next.node.val < position.node.val
              exact ⟨⟨afterValid, by omega⟩, progress.1⟩
    · exact ⟨valid, Nat.le_refl _⟩
  obtain ⟨⟨result, after⟩, returned, checked⟩ := spec_imp_exists specification
  exact ⟨result, after, returned, checked⟩

theorem walk_site_bounded {ctx : Context} (level : Level) (menu : Menu)
    (input : OccSharedPathInput) (start : Usize) (before : Meter) (valid : Cost.Valid before)
    (formed : (Maps.level level).Valid ctx) :
    ∃ result after, dependent_occurrence_shared.walk_site level menu input start before = ok (result, after) ∧
      Cost.Valid after ∧ after.work.spent.val ≤ before.work.spent.val + 6 + 4 * level.nodes.val.length := by
  obtain ⟨started, middle, startRun, middleValid, _, _, startWork⟩ :=
    start_site_accounted level menu input start before valid
  cases started with
  | Err error =>
      refine ⟨.Err error, middle, ?_, middleValid, by omega⟩
      simp [dependent_occurrence_shared.walk_site, startRun, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok cursor =>
      have bounded := start_site_node_bound level menu input start cursor before middle valid formed startRun
      obtain ⟨result, after, walked, afterValid, loopWork⟩ :=
        walk_site_loop_bounded level input middle cursor middleValid formed
      refine ⟨result, after, ?_, afterValid, by omega⟩
      simpa [dependent_occurrence_shared.walk_site, startRun, core.result.Result.Insts.CoreOpsTry.branch] using walked

private theorem StartEdge.assoc_word {ctx : Context} {level : Level} {input : OccSharedPathInput}
    {start : Usize} {cursor : WalkCursor} (edge : StartEdge level input start .HeadAssoc cursor)
    (formed : (Maps.level level).Valid ctx) (word : List SiteTag)
    (reads : ReadsWord input cursor.cursor.val word) (slot : Fin (Maps.level level).emissions.length)
    (parsed : ((Maps.level level).unfold (cursor.node.val + 1) cursor.node.val).parse
      (word.map Maps.siteTag) = some slot) :
    ∃ actual : List SiteTag, ReadsWord input start.val actual ∧
      cursor.cursor.val + word.length = start.val + actual.length ∧
      ((Maps.level level).actualShape .headAssoc).parse (actual.map Maps.siteTag) = some slot := by
  cases edge with
  | assocLeft outer inside read advanced =>
      have shape := assoc_shape (Maps.level level) formed _ _ _ _
        (by simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) outer)
        (by simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) inside)
      refine ⟨.Left :: word, ReadsWord.cons _ read advanced reads, by simp only [List.length_cons]; omega, ?_⟩
      rw [shape]
      simpa [SharedSource.Shape.parse, Maps.siteTag] using parsed
  | assocMiddle outer inside readFirst advancedFirst readSecond advancedSecond =>
      have shape := assoc_shape (Maps.level level) formed _ _ _ _
        (by simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) outer)
        (by simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) inside)
      refine ⟨.Right :: .Left :: word,
        ReadsWord.cons _ readFirst advancedFirst (ReadsWord.cons _ readSecond advancedSecond reads),
        by simp only [List.length_cons]; omega, ?_⟩
      rw [shape]
      simpa [SharedSource.Shape.parse, Maps.siteTag] using parsed
  | assocRight outer inside readFirst advancedFirst readSecond advancedSecond =>
      have shape := assoc_shape (Maps.level level) formed _ _ _ _
        (by simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) outer)
        (by simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) inside)
      refine ⟨.Right :: .Right :: word,
        ReadsWord.cons _ readFirst advancedFirst (ReadsWord.cons _ readSecond advancedSecond reads),
        by simp only [List.length_cons]; omega, ?_⟩
      rw [shape]
      simpa [SharedSource.Shape.parse, Maps.siteTag] using parsed

private theorem swapped_parse {ctx : Context} (level : SharedSource.Level) (formed : level.Valid ctx)
    (entries : List Nat) (outer : level.nodes[level.base]? = some (.captured entries))
    (count : entries.length = 2) (first : Bool) (identifier : Nat)
    (entry : entries[if first then 1 else 0]? = some identifier)
    (capture : SharedSource.Capture) (kept : level.captures[identifier]? = some capture)
    (word : List SharedSource.SiteTag) (slot : Fin level.emissions.length)
    (parsed : (level.unfold (capture.child + 1) capture.child).parse word = some slot) :
    (level.actualShape .swapCapturedPair).parse (.capture (if first then 0 else 1) :: word) = some slot := by
  have ranks := formed.nodes level.base _ outer
  obtain ⟨actual, actualLookup, backward⟩ := ranks identifier (List.mem_of_getElem? entry)
  have same : actual = capture := Option.some.inj (actualLookup.symm.trans kept)
  cases same
  have stable := unfold_child level formed level.base capture.child backward
  rw [stable] at parsed
  have baseStable := unfold_child level formed level.nodes.length level.base formed.base
  obtain ⟨firstIdentifier, secondIdentifier, pair⟩ := List.length_eq_two.mp count
  rw [pair] at outer entry
  rw [SharedSource.Level.actualShape, SharedSource.Level.shape, ← baseStable]
  simp only [SharedSource.Level.unfold, outer, SharedSource.Shape.present]
  cases first <;> simp at entry
  · subst identifier
    simpa [SharedSource.Shape.swapPair, SharedSource.Shape.parse, kept] using parsed
  · subst identifier
    simpa [SharedSource.Shape.swapPair, SharedSource.Shape.parse, kept] using parsed

private theorem StartEdge.swap_word {ctx : Context} {level : Level} {input : OccSharedPathInput}
    {start : Usize} {cursor : WalkCursor} (edge : StartEdge level input start .SwapCapturedPair cursor)
    (formed : (Maps.level level).Valid ctx) (word : List SiteTag)
    (reads : ReadsWord input cursor.cursor.val word) (slot : Fin (Maps.level level).emissions.length)
    (parsed : ((Maps.level level).unfold (cursor.node.val + 1) cursor.node.val).parse
      (word.map Maps.siteTag) = some slot) :
    ∃ actual : List SiteTag, ReadsWord input start.val actual ∧
      cursor.cursor.val + word.length = start.val + actual.length ∧
      ((Maps.level level).actualShape .swapCapturedPair).parse (actual.map Maps.siteTag) = some slot := by
  cases edge with
  | @swapFirst entries identifier next capture outer count read entry kept advanced =>
      refine ⟨.Capture 0#usize :: word, ReadsWord.cons _ read advanced reads,
        by simp only [List.length_cons]; omega, ?_⟩
      have mapped := swapped_parse (Maps.level level) formed (entries.val.map fun value => value.val)
        (by simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) outer)
        (by simpa using count) true identifier.val
        (by simpa using congrArg (Option.map (fun value : Usize => value.val)) entry)
        (Maps.capture capture)
        (by simpa [Maps.level] using congrArg (Option.map Maps.capture) kept)
        (word.map Maps.siteTag) slot parsed
      simpa [Maps.siteTag] using mapped
  | @swapSecond entries identifier next capture outer count read entry kept advanced =>
      refine ⟨.Capture 1#usize :: word, ReadsWord.cons _ read advanced reads,
        by simp only [List.length_cons]; omega, ?_⟩
      have mapped := swapped_parse (Maps.level level) formed (entries.val.map fun value => value.val)
        (by simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) outer)
        (by simpa using count) false identifier.val
        (by simpa using congrArg (Option.map (fun value : Usize => value.val)) entry)
        (Maps.capture capture)
        (by simpa [Maps.level] using congrArg (Option.map Maps.capture) kept)
        (word.map Maps.siteTag) slot parsed
      simpa [Maps.siteTag] using mapped

private theorem StartEdge.word {ctx : Context} {level : Level} {input : OccSharedPathInput}
    {start : Usize} {cursor : WalkCursor} {menu : Menu} (edge : StartEdge level input start menu cursor)
    (formed : (Maps.level level).Valid ctx) (word : List SiteTag)
    (reads : ReadsWord input cursor.cursor.val word) (slot : Fin (Maps.level level).emissions.length)
    (parsed : ((Maps.level level).unfold (cursor.node.val + 1) cursor.node.val).parse
      (word.map Maps.siteTag) = some slot) :
    ∃ actual : List SiteTag, ReadsWord input start.val actual ∧
      cursor.cursor.val + word.length = start.val + actual.length ∧
      ((Maps.level level).actualShape (Maps.menu menu)).parse (actual.map Maps.siteTag) = some slot := by
  cases menu with
  | Original =>
      cases edge
      refine ⟨word, reads, rfl, ?_⟩
      have stable := unfold_child (Maps.level level) formed (Maps.level level).nodes.length level.base.val formed.base
      change ((Maps.level level).unfold (Maps.level level).nodes.length level.base.val).parse
        (word.map Maps.siteTag) = some slot
      rw [← stable]
      exact parsed
  | HeadAssoc => exact edge.assoc_word formed word reads slot parsed
  | SwapCapturedPair => exact edge.swap_word formed word reads slot parsed

theorem walk_site_sound {ctx : Context} (level : Level) (menu : Menu) (input : OccSharedPathInput)
    (start : Usize) (meter after : Meter) (parsed : Parsed) (valid : Cost.Valid meter)
    (formed : (Maps.level level).Valid ctx)
    (returned : dependent_occurrence_shared.walk_site level menu input start meter = ok (.Ok parsed, after)) :
    ∃ word : List SiteTag,
      (∀ index : Fin word.length,
        inputAt input (start.val + index.val) = some (word.get index)) ∧
      parsed.end.val = start.val + word.length ∧
      ∃ site : Scheduled.Site ((Maps.level level).actualCode (Maps.menu menu)),
        SharedSource.siteWord site = word.map Maps.siteTag ∧
        (((Maps.level level).actualShape (Maps.menu menu)).slot site).val = parsed.slot.val := by
  obtain ⟨startResult, middle, started, middleValid, _, _, meaning, _⟩ :=
    start_site_refined level menu input start meter valid
  cases startResult with
  | Err error =>
      simp [dependent_occurrence_shared.walk_site, started, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at returned
  | Ok cursor =>
      have called : dependent_occurrence_shared.walk_site_loop level input middle cursor = ok (.Ok parsed, after) := by
        simpa [dependent_occurrence_shared.walk_site, started, core.result.Result.Insts.CoreOpsTry.branch] using returned
      obtain ⟨tail, reads, endEq, slot, slotEq, parsedTail⟩ :=
        walk_site_loop_sound level input middle after cursor parsed middleValid formed called
      obtain ⟨word, allReads, length, parsedWord⟩ :=
        (meaning cursor rfl).word formed tail reads slot parsedTail
      obtain ⟨site, words, selected⟩ :=
        ((Maps.level level).actualShape (Maps.menu menu)).exists_site_of_parse _ slot parsedWord
      exact ⟨word, allReads, by omega, site, words, (congrArg Fin.val selected).trans slotEq⟩

theorem walk_site_word_site {ctx : Context} (level : Level) (menu : Menu) (word : alloc.vec.Vec SiteTag)
    (meter after : Meter) (parsed : Parsed) (valid : Cost.Valid meter)
    (formed : (Maps.level level).Valid ctx)
    (returned : dependent_occurrence_shared.walk_site level menu (.Word word) 0#usize meter =
      ok (.Ok parsed, after)) (finished : parsed.end.val = word.val.length) :
    ∃ site : Scheduled.Site ((Maps.level level).actualCode (Maps.menu menu)),
      SharedSource.siteWord site = word.val.map Maps.siteTag ∧
      (((Maps.level level).actualShape (Maps.menu menu)).slot site).val = parsed.slot.val := by
  obtain ⟨actual, reads, endEq, site, words, selected⟩ :=
    walk_site_sound level menu (.Word word) 0#usize meter after parsed valid formed returned
  have length : word.val.length = actual.length := by simpa [finished] using endEq
  have equal : word.val = actual := by
    apply List.ext_getElem length
    intro index wordBound actualBound
    have same := reads ⟨index, actualBound⟩
    have located : word.val[index]? = some actual[index] := by simpa [inputAt] using same
    exact (List.getElem?_eq_some_iff.mp located).2
  exact ⟨site, by simpa only [equal] using words, selected⟩

private theorem site_release_transport {first second : Scheduled.Code} (same : first = second)
    (site : Scheduled.Site first) :
    (cast (congrArg Scheduled.Site same) site).release = site.release := by
  cases same
  rfl

private theorem shape_eq_site {terms : List SharedSource.Term}
    {first second : SharedSource.Shape terms.length} (same : first = second)
    (site : Scheduled.Site (first.code terms)) :
    ∃ retained : Scheduled.Site (second.code terms),
      SharedSource.siteWord retained = SharedSource.siteWord site ∧ retained.release = site.release := by
  cases same
  exact ⟨site, rfl, rfl⟩

private theorem shape_emit_site (terms : List SharedSource.Term) (release : Nat) (slot : Fin terms.length) :
    ∃ site : Scheduled.Site ((SharedSource.Shape.emit release slot).code terms),
      SharedSource.siteWord site = [.emit] ∧ site.release = release := by
  rw [SharedSource.Shape.code]
  exact ⟨.emit, rfl, rfl⟩

private theorem shape_left_site {terms : List SharedSource.Term}
    (first second : SharedSource.Shape terms.length) (inner : Scheduled.Site (first.code terms)) :
    ∃ site : Scheduled.Site ((first.choice second).code terms),
      SharedSource.siteWord site = .left :: SharedSource.siteWord inner ∧ site.release = inner.release := by
  rw [SharedSource.Shape.code]
  exact ⟨.left inner, rfl, rfl⟩

private theorem shape_right_site {terms : List SharedSource.Term}
    (first second : SharedSource.Shape terms.length) (inner : Scheduled.Site (second.code terms)) :
    ∃ site : Scheduled.Site ((first.choice second).code terms),
      SharedSource.siteWord site = .right :: SharedSource.siteWord inner ∧ site.release = inner.release := by
  rw [SharedSource.Shape.code]
  exact ⟨.right inner, rfl, rfl⟩

private theorem shape_gate_site {terms : List SharedSource.Term} (release : Nat)
    (child : SharedSource.Shape terms.length) (inner : Scheduled.Site (child.code terms)) :
    ∃ site : Scheduled.Site ((SharedSource.Shape.gate release child).code terms),
      SharedSource.siteWord site = .gate :: SharedSource.siteWord inner ∧
        site.release = max release inner.release := by
  rw [SharedSource.Shape.code]
  exact ⟨.gate inner, rfl, rfl⟩

private theorem shape_capture_site {terms : List SharedSource.Term}
    (children : List (Nat × SharedSource.Shape terms.length)) (index : Fin children.length)
    (inner : Scheduled.Site ((children.get index).2.code terms)) :
    ∃ site : Scheduled.Site ((SharedSource.Shape.captured children).code terms),
      SharedSource.siteWord site = .capture index.val :: SharedSource.siteWord inner ∧
        site.release = max (children.get index).1 inner.release := by
  rw [SharedSource.Shape.code]
  let mapped : List (Nat × Scheduled.Code) := children.map fun child => (child.1, child.2.code terms)
  let position : Fin mapped.length := ⟨index.val, by simp [mapped]⟩
  have childCode : (mapped.get position).2 = (children.get index).2.code terms := by
    simp [mapped, position, List.get_eq_getElem]
  let selected := cast (congrArg Scheduled.Site childCode.symm) inner
  refine ⟨.captured position selected, ?_, ?_⟩
  · change .capture position.val :: SharedSource.siteWord selected = _
    rw [SharedSource.siteWord_transport childCode.symm inner]
  · change max (mapped.get position).1 selected.release = _
    rw [site_release_transport childCode.symm inner]
    simp [mapped, position, List.get_eq_getElem]

private theorem WalkTrace.released {ctx : Context} {level : Level} {input : OccSharedPathInput}
    {meter after : Meter} {cursor : WalkCursor}
    {result : core.result.Result Parsed dependent_occurrence_shared.OccSharedError}
    (trace : WalkTrace level input meter cursor result after) (formed : (Maps.level level).Valid ctx) :
    ∀ parsed, result = .Ok parsed → ∃ word : List SiteTag,
      ReadsWord input cursor.cursor.val word ∧ parsed.end.val = cursor.cursor.val + word.length ∧
      ∃ site : Scheduled.Site
        (((Maps.level level).unfold (cursor.node.val + 1) cursor.node.val).code (Maps.level level).emissions),
        SharedSource.siteWord site = word.map Maps.siteTag ∧
        parsed.release.val = max cursor.release.val site.release := by
  induction trace with
  | refused valid returned =>
      intro parsed impossible
      cases impossible
  | @finished meter cursor emittedParsed after valid returned =>
      intro parsed same
      cases same
      have edge := walk_step_edge _ _ _ _ _ _ valid returned
      cases edge with
      | @emitted emitted slot next release located read advanced released =>
          have retained : (Maps.level level).nodes[cursor.node.val]? = some (.emit emitted.val slot.val) := by
            simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) located
          have bounded := formed.nodes cursor.node.val _ retained
          change slot.val < (Maps.level level).emissions.length at bounded
          have parent : (Maps.level level).unfold (cursor.node.val + 1) cursor.node.val =
              .emit emitted.val ⟨slot.val, bounded⟩ := by
            simp [SharedSource.Level.unfold, retained, bounded]
          obtain ⟨inner, words, releases⟩ := shape_emit_site (Maps.level level).emissions emitted.val ⟨slot.val, bounded⟩
          obtain ⟨site, siteWords, siteRelease⟩ := shape_eq_site parent.symm inner
          refine ⟨[.Emit], ?_, by simpa using advanced, site, ?_, ?_⟩
          · intro index
            have zero : index.val = 0 := by have := index.isLt; simp only [List.length_singleton] at this; omega
            simpa [zero] using read
          · rw [siteWords, words]
            rfl
          · rw [siteRelease, releases]
            exact released
  | @continued meter cursor next intermediate result after valid returned tail ih =>
      intro parsed same
      obtain ⟨word, reads, endEq, inner, words, releases⟩ := ih parsed same
      have edge := walk_step_edge _ _ _ _ _ _ valid returned
      have progress := StepEdge.progress formed edge
      have stable := unfold_child (Maps.level level) formed cursor.node.val next.node.val progress.1
      obtain ⟨retained, retainedWords, retainedRelease⟩ := shape_eq_site stable inner
      cases edge with
      | @left left right nextCursor located read advanced =>
          have node : (Maps.level level).nodes[cursor.node.val]? = some (.choice left.val right.val) := by
            simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) located
          have parent : (Maps.level level).unfold (cursor.node.val + 1) cursor.node.val =
              .choice ((Maps.level level).unfold cursor.node.val left.val)
                ((Maps.level level).unfold cursor.node.val right.val) := by
            simp [SharedSource.Level.unfold, node]
          obtain ⟨wrapped, wrappedWords, wrappedRelease⟩ := shape_left_site _ _ retained
          obtain ⟨site, siteWords, siteRelease⟩ := shape_eq_site parent.symm wrapped
          refine ⟨.Left :: word, ReadsWord.cons _ read advanced reads,
            by simp only [List.length_cons]; omega, site, ?_, ?_⟩
          · rw [siteWords, wrappedWords, retainedWords, words]
            rfl
          · rw [siteRelease, wrappedRelease, retainedRelease]
            exact releases
      | @right left right nextCursor located read advanced =>
          have node : (Maps.level level).nodes[cursor.node.val]? = some (.choice left.val right.val) := by
            simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) located
          have parent : (Maps.level level).unfold (cursor.node.val + 1) cursor.node.val =
              .choice ((Maps.level level).unfold cursor.node.val left.val)
                ((Maps.level level).unfold cursor.node.val right.val) := by
            simp [SharedSource.Level.unfold, node]
          obtain ⟨wrapped, wrappedWords, wrappedRelease⟩ := shape_right_site _ _ retained
          obtain ⟨site, siteWords, siteRelease⟩ := shape_eq_site parent.symm wrapped
          refine ⟨.Right :: word, ReadsWord.cons _ read advanced reads,
            by simp only [List.length_cons]; omega, site, ?_, ?_⟩
          · rw [siteWords, wrappedWords, retainedWords, words]
            rfl
          · rw [siteRelease, wrappedRelease, retainedRelease]
            exact releases
      | @gated gated child nextCursor release located read advanced released =>
          have node : (Maps.level level).nodes[cursor.node.val]? = some (.gate gated.val child.val) := by
            simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) located
          have parent : (Maps.level level).unfold (cursor.node.val + 1) cursor.node.val =
              .gate gated.val ((Maps.level level).unfold cursor.node.val child.val) := by
            simp [SharedSource.Level.unfold, node]
          obtain ⟨wrapped, wrappedWords, wrappedRelease⟩ := shape_gate_site gated.val _ retained
          obtain ⟨site, siteWords, siteRelease⟩ := shape_eq_site parent.symm wrapped
          refine ⟨.Gate :: word, ReadsWord.cons _ read advanced reads,
            by simp only [List.length_cons]; omega, site, ?_, ?_⟩
          · rw [siteWords, wrappedWords, retainedWords, words]
            rfl
          · rw [siteRelease, wrappedRelease, retainedRelease]
            rw [released] at releases
            simpa only [Nat.max_assoc] using releases
      | @captured entries position identifier nextCursor release capture located read entry kept advanced released =>
          have node : (Maps.level level).nodes[cursor.node.val]? =
              some (.captured (entries.val.map fun value => value.val)) := by
            simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) located
          let children : List (Nat × SharedSource.Shape (Maps.level level).emissions.length) :=
            (entries.val.map fun value => value.val).map fun index =>
              match (Maps.level level).captures[index]? with
              | none => (0, .empty)
              | some child => (child.release, (Maps.level level).unfold cursor.node.val child.child)
          have parent : (Maps.level level).unfold (cursor.node.val + 1) cursor.node.val = .captured children := by
            simp [SharedSource.Level.unfold, node, children]
            intro _ _
            rfl
          have bound := (List.getElem?_eq_some_iff.mp entry).1
          let index : Fin children.length := ⟨position.val, by simpa [children] using bound⟩
          have childRecord : children.get index =
              (capture.release.val, (Maps.level level).unfold cursor.node.val capture.child.val) := by
            simp [children, index, List.get_eq_getElem, (List.getElem?_eq_some_iff.mp entry).2,
              Maps.level, Maps.capture, kept]
          have capturedRelease : (children.get index).1 = capture.release.val := congrArg Prod.fst childRecord
          obtain ⟨selected, selectedWords, selectedRelease⟩ :=
            shape_eq_site (congrArg Prod.snd childRecord).symm retained
          obtain ⟨wrapped, wrappedWords, wrappedRelease⟩ := shape_capture_site children index selected
          obtain ⟨site, siteWords, siteRelease⟩ := shape_eq_site parent.symm wrapped
          refine ⟨.Capture position :: word, ReadsWord.cons _ read advanced reads,
            by simp only [List.length_cons]; omega, site, ?_, ?_⟩
          · rw [siteWords, wrappedWords, selectedWords, retainedWords, words]
            rfl
          · rw [siteRelease, wrappedRelease, capturedRelease, selectedRelease, retainedRelease]
            rw [released] at releases
            simpa only [Nat.max_assoc] using releases

private theorem ReadsWord.unique {input : OccSharedPathInput} {start : Nat} {first second : List SiteTag}
    (left : ReadsWord input start first) (right : ReadsWord input start second)
    (same : first.length = second.length) : first = second := by
  apply List.ext_getElem same
  intro index leftBound rightBound
  exact Option.some.inj ((left ⟨index, leftBound⟩).symm.trans (right ⟨index, rightBound⟩))

theorem walk_site_loop_released {ctx : Context} (level : Level) (input : OccSharedPathInput)
    (meter after : Meter) (cursor : WalkCursor) (parsed : Parsed) (valid : Cost.Valid meter)
    (formed : (Maps.level level).Valid ctx)
    (returned : dependent_occurrence_shared.walk_site_loop level input meter cursor = ok (.Ok parsed, after)) :
    ∃ word : List SiteTag,
      (∀ index : Fin word.length,
        inputAt input (cursor.cursor.val + index.val) = some (word.get index)) ∧
      parsed.end.val = cursor.cursor.val + word.length ∧
      ∃ site : Scheduled.Site
        (((Maps.level level).unfold (cursor.node.val + 1) cursor.node.val).code (Maps.level level).emissions),
        SharedSource.siteWord site = word.map Maps.siteTag ∧
        (((Maps.level level).unfold (cursor.node.val + 1) cursor.node.val).slot site).val = parsed.slot.val ∧
        parsed.release.val = max cursor.release.val site.release := by
  obtain ⟨result, final, actual, trace, _⟩ := walk_site_loop_trace level input meter cursor valid
  have same := Result.ok.inj (returned.symm.trans actual)
  cases same
  obtain ⟨word, reads, endEq, site, words, releases⟩ := trace.released formed parsed rfl
  obtain ⟨other, otherReads, otherEnd, slot, slotEq, parsedWord⟩ := trace.word formed parsed rfl
  have equal := ReadsWord.unique reads otherReads (by omega)
  have parsedSite : ((Maps.level level).unfold (cursor.node.val + 1) cursor.node.val).parse
      (SharedSource.siteWord site) = some slot := by
    rw [words, equal]
    exact parsedWord
  have selected := ((Maps.level level).unfold (cursor.node.val + 1) cursor.node.val).slot_eq_of_parse
    site slot parsedSite
  exact ⟨word, reads, endEq, site, words, (congrArg Fin.val selected).trans slotEq, releases⟩

private theorem swapped_site {ctx : Context} (level : SharedSource.Level) (formed : level.Valid ctx)
    (entries : List Nat) (outer : level.nodes[level.base]? = some (.captured entries))
    (count : entries.length = 2) (first : Bool) (identifier : Nat)
    (entry : entries[if first then 1 else 0]? = some identifier)
    (capture : SharedSource.Capture) (kept : level.captures[identifier]? = some capture)
    (inner : Scheduled.Site ((level.unfold (capture.child + 1) capture.child).code level.emissions)) :
    ∃ site : Scheduled.Site (level.actualCode .swapCapturedPair),
      SharedSource.siteWord site = .capture (if first then 0 else 1) :: SharedSource.siteWord inner ∧
      site.release = max capture.release inner.release := by
  have ranks := formed.nodes level.base _ outer
  obtain ⟨actual, actualLookup, backward⟩ := ranks identifier (List.mem_of_getElem? entry)
  have same : actual = capture := Option.some.inj (actualLookup.symm.trans kept)
  cases same
  have stable := unfold_child level formed level.base capture.child backward
  obtain ⟨retained, retainedWords, retainedRelease⟩ := shape_eq_site stable inner
  have baseStable := unfold_child level formed level.nodes.length level.base formed.base
  obtain ⟨firstIdentifier, secondIdentifier, pair⟩ := List.length_eq_two.mp count
  rw [pair] at outer entry
  let child (identifier : Nat) : Nat × SharedSource.Shape level.emissions.length :=
    match level.captures[identifier]? with
    | none => (0, .empty)
    | some captured => (captured.release, level.unfold level.base captured.child)
  let children := [child secondIdentifier, child firstIdentifier]
  have parent : level.actualShape .swapCapturedPair = .captured children := by
    rw [SharedSource.Level.actualShape, SharedSource.Level.shape, ← baseStable]
    simp [SharedSource.Level.unfold, outer, SharedSource.Shape.present, SharedSource.Shape.swapPair, children, child]
    exact ⟨rfl, rfl⟩
  let index : Fin children.length := ⟨if first then 0 else 1, by cases first <;> simp [children]⟩
  have childRecord : children.get index = (capture.release, level.unfold level.base capture.child) := by
    cases first <;> simp at entry
    · subst identifier
      simp [children, child, index, kept]
    · subst identifier
      simp [children, child, index, kept]
  have capturedRelease : (children.get index).1 = capture.release := congrArg Prod.fst childRecord
  obtain ⟨selected, selectedWords, selectedRelease⟩ := shape_eq_site (congrArg Prod.snd childRecord).symm retained
  obtain ⟨wrapped, wrappedWords, wrappedRelease⟩ := shape_capture_site children index selected
  obtain ⟨site, siteWords, siteRelease⟩ := shape_eq_site parent.symm wrapped
  refine ⟨site, ?_, ?_⟩
  · rw [siteWords, wrappedWords, selectedWords, retainedWords]
  · rw [siteRelease, wrappedRelease, capturedRelease, selectedRelease, retainedRelease]

private theorem StartEdge.released {ctx : Context} {level : Level} {input : OccSharedPathInput}
    {start : Usize} {cursor : WalkCursor} {menu : Menu} (edge : StartEdge level input start menu cursor)
    (formed : (Maps.level level).Valid ctx) (word : List SiteTag)
    (reads : ReadsWord input cursor.cursor.val word)
    (inner : Scheduled.Site
      (((Maps.level level).unfold (cursor.node.val + 1) cursor.node.val).code (Maps.level level).emissions))
    (innerWords : SharedSource.siteWord inner = word.map Maps.siteTag) (release : Nat)
    (releases : release = max cursor.release.val inner.release) :
    ∃ actual : List SiteTag, ReadsWord input start.val actual ∧
      cursor.cursor.val + word.length = start.val + actual.length ∧
      ∃ site : Scheduled.Site ((Maps.level level).actualCode (Maps.menu menu)),
        SharedSource.siteWord site = actual.map Maps.siteTag ∧ release = site.release := by
  cases edge with
  | original =>
      have stable := unfold_child (Maps.level level) formed (Maps.level level).nodes.length level.base.val formed.base
      obtain ⟨site, siteWords, siteRelease⟩ := shape_eq_site stable inner
      refine ⟨word, reads, rfl, site, siteWords.trans innerWords, ?_⟩
      rw [siteRelease]
      simpa using releases
  | @assocLeft first second third innerNode next outer inside read advanced =>
      have parent := assoc_shape (Maps.level level) formed _ _ _ _
        (by simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) outer)
        (by simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) inside)
      obtain ⟨wrapped, wrappedWords, wrappedRelease⟩ := shape_left_site
        ((Maps.level level).unfold (first.val + 1) first.val)
        (.choice ((Maps.level level).unfold (second.val + 1) second.val)
          ((Maps.level level).unfold (third.val + 1) third.val)) inner
      obtain ⟨site, siteWords, siteRelease⟩ := shape_eq_site parent.symm wrapped
      refine ⟨.Left :: word, ReadsWord.cons _ read advanced reads,
        by simp only [List.length_cons]; omega, site, ?_, ?_⟩
      · rw [siteWords, wrappedWords, innerWords]
        rfl
      · rw [siteRelease, wrappedRelease]
        simpa using releases
  | @assocMiddle first second third innerNode middle next outer inside readFirst advancedFirst readSecond advancedSecond =>
      have parent := assoc_shape (Maps.level level) formed _ _ _ _
        (by simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) outer)
        (by simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) inside)
      obtain ⟨selected, selectedWords, selectedRelease⟩ := shape_left_site
        ((Maps.level level).unfold (second.val + 1) second.val)
        ((Maps.level level).unfold (third.val + 1) third.val) inner
      obtain ⟨wrapped, wrappedWords, wrappedRelease⟩ := shape_right_site
        ((Maps.level level).unfold (first.val + 1) first.val)
        (.choice ((Maps.level level).unfold (second.val + 1) second.val)
          ((Maps.level level).unfold (third.val + 1) third.val)) selected
      obtain ⟨site, siteWords, siteRelease⟩ := shape_eq_site parent.symm wrapped
      refine ⟨.Right :: .Left :: word,
        ReadsWord.cons _ readFirst advancedFirst (ReadsWord.cons _ readSecond advancedSecond reads),
        by simp only [List.length_cons]; omega, site, ?_, ?_⟩
      · rw [siteWords, wrappedWords, selectedWords, innerWords]
        rfl
      · rw [siteRelease, wrappedRelease, selectedRelease]
        simpa using releases
  | @assocRight first second third innerNode middle next outer inside readFirst advancedFirst readSecond advancedSecond =>
      have parent := assoc_shape (Maps.level level) formed _ _ _ _
        (by simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) outer)
        (by simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) inside)
      obtain ⟨selected, selectedWords, selectedRelease⟩ := shape_right_site
        ((Maps.level level).unfold (second.val + 1) second.val)
        ((Maps.level level).unfold (third.val + 1) third.val) inner
      obtain ⟨wrapped, wrappedWords, wrappedRelease⟩ := shape_right_site
        ((Maps.level level).unfold (first.val + 1) first.val)
        (.choice ((Maps.level level).unfold (second.val + 1) second.val)
          ((Maps.level level).unfold (third.val + 1) third.val)) selected
      obtain ⟨site, siteWords, siteRelease⟩ := shape_eq_site parent.symm wrapped
      refine ⟨.Right :: .Right :: word,
        ReadsWord.cons _ readFirst advancedFirst (ReadsWord.cons _ readSecond advancedSecond reads),
        by simp only [List.length_cons]; omega, site, ?_, ?_⟩
      · rw [siteWords, wrappedWords, selectedWords, innerWords]
        rfl
      · rw [siteRelease, wrappedRelease, selectedRelease]
        simpa using releases
  | @swapFirst entries identifier next capture outer count read entry kept advanced =>
      obtain ⟨site, siteWords, siteRelease⟩ :=
        swapped_site (Maps.level level) formed (entries.val.map fun value => value.val)
          (by simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) outer)
          (by simpa using count) true identifier.val
          (by simpa using congrArg (Option.map (fun value : Usize => value.val)) entry)
          (Maps.capture capture)
          (by simpa [Maps.level] using congrArg (Option.map Maps.capture) kept) inner
      refine ⟨.Capture 0#usize :: word, ReadsWord.cons _ read advanced reads,
        by simp only [List.length_cons]; omega, site, ?_, releases.trans siteRelease.symm⟩
      rw [siteWords, innerWords]
      rfl
  | @swapSecond entries identifier next capture outer count read entry kept advanced =>
      obtain ⟨site, siteWords, siteRelease⟩ :=
        swapped_site (Maps.level level) formed (entries.val.map fun value => value.val)
          (by simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) outer)
          (by simpa using count) false identifier.val
          (by simpa using congrArg (Option.map (fun value : Usize => value.val)) entry)
          (Maps.capture capture)
          (by simpa [Maps.level] using congrArg (Option.map Maps.capture) kept) inner
      refine ⟨.Capture 1#usize :: word, ReadsWord.cons _ read advanced reads,
        by simp only [List.length_cons]; omega, site, ?_, releases.trans siteRelease.symm⟩
      rw [siteWords, innerWords]
      rfl

theorem walk_site_released {ctx : Context} (level : Level) (menu : Menu) (input : OccSharedPathInput)
    (start : Usize) (meter after : Meter) (parsed : Parsed) (valid : Cost.Valid meter)
    (formed : (Maps.level level).Valid ctx)
    (returned : dependent_occurrence_shared.walk_site level menu input start meter = ok (.Ok parsed, after)) :
    ∃ word : List SiteTag,
      (∀ index : Fin word.length,
        inputAt input (start.val + index.val) = some (word.get index)) ∧
      parsed.end.val = start.val + word.length ∧
      ∃ site : Scheduled.Site ((Maps.level level).actualCode (Maps.menu menu)),
        SharedSource.siteWord site = word.map Maps.siteTag ∧
        (((Maps.level level).actualShape (Maps.menu menu)).slot site).val = parsed.slot.val ∧
        parsed.release.val = site.release := by
  obtain ⟨startResult, middle, started, middleValid, _, _, meaning, _⟩ :=
    start_site_refined level menu input start meter valid
  cases startResult with
  | Err error =>
      simp [dependent_occurrence_shared.walk_site, started, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at returned
  | Ok cursor =>
      have called : dependent_occurrence_shared.walk_site_loop level input middle cursor = ok (.Ok parsed, after) := by
        simpa [dependent_occurrence_shared.walk_site, started, core.result.Result.Insts.CoreOpsTry.branch] using returned
      obtain ⟨tail, tailReads, tailEnd, inner, innerWords, _, innerRelease⟩ :=
        walk_site_loop_released level input middle after cursor parsed middleValid formed called
      obtain ⟨word, reads, endEq, site, words, releases⟩ :=
        (meaning cursor rfl).released formed tail tailReads inner innerWords parsed.release.val innerRelease
      obtain ⟨other, otherReads, otherEnd, otherSite, otherWords, otherSlot⟩ :=
        walk_site_sound level menu input start meter after parsed valid formed returned
      have equal := ReadsWord.unique reads otherReads (by omega)
      have same : site = otherSite := SharedSource.siteWord_injective (by rw [words, equal, otherWords])
      subst otherSite
      exact ⟨word, reads, by omega, site, words, otherSlot, releases⟩

/-- Exact initialized tag window; cells outside it may contain arbitrary stale data. -/
structure StoredWord (scratch : Scratch) (first past : Usize) (word : List SiteTag) : Prop where
  length : past.val = first.val + word.length
  bounded : past.val ≤ scratch.tags.val.length
  lookup : ∀ index : Fin word.length,
    scratch.tags.val[first.val + index.val]? = some ⟨some (word.get index)⟩

private theorem StoredWord.empty (scratch : Scratch) (first : Usize)
    (bounded : first.val ≤ scratch.tags.val.length) : StoredWord scratch first first [] :=
  ⟨by simp, bounded, fun index => Fin.elim0 index⟩

private theorem StoredWord.same_tags {scratch : Scratch} {first past : Usize} {word : List SiteTag}
    (stored : StoredWord scratch first past word) (after : Scratch) (unchanged : after.tags = scratch.tags) :
    StoredWord after first past word :=
  ⟨stored.length, by simpa [unchanged] using stored.bounded,
    by intro index; simpa [unchanged] using stored.lookup index⟩

private theorem StoredWord.tag_at {scratch : Scratch} {first past : Usize} {word : List SiteTag}
    (stored : StoredWord scratch first past word) (index : Fin word.length) (coordinate : Usize)
    (located : coordinate.val = first.val + index.val) :
    dependent_occurrence_shared.tag_at scratch coordinate = ok (.Ok (word.get index)) := by
  rw [Evaluation.tag_at_exact]
  simp [located, stored.lookup index]

private theorem StoredWord.store_tag {scratch after : Scratch} {first past : Usize} {word : List SiteTag}
    (stored : StoredWord scratch first past word) (index : Usize) (tag : SiteTag)
    (bounded : index.val < scratch.tags.val.length) (later : past.val ≤ index.val)
    (returned : dependent_occurrence_shared.store_tag scratch index tag = ok (.Ok (), after)) :
    StoredWord after first past word := by
  let prior := scratch.tags.val[index.val]
  have located : scratch.tags.val[index.val]? = some prior := by simp [prior, bounded]
  have same := Result.ok.inj (returned.symm.trans (Evaluation.store_tag_exact scratch index tag prior located))
  have buffer : after = { scratch with tags := scratch.tags.set index ⟨some tag⟩ } := congrArg Prod.snd same
  rw [buffer]
  refine ⟨stored.length, ?_, ?_⟩
  · simpa [alloc.vec.Vec.set] using stored.bounded
  · intro point
    have before : first.val + point.val < index.val := by have := point.isLt; have := stored.length; omega
    simpa [alloc.vec.Vec.set, show index.val ≠ first.val + point.val by omega] using stored.lookup point

theorem successor_success (value : Usize) (bounded : value.val < Usize.max) :
    ∃ next, dependent_occurrence_shared.successor value = ok (.Ok next) ∧ next.val = value.val + 1 := by
  have specification := Usize.checked_add_bv_spec value 1#usize
  cases checked : Usize.checked_add value 1#usize with
  | none =>
      rw [checked] at specification
      have impossible : Usize.max < value.val + 1 := by simpa using specification
      omega
  | some next =>
      rw [checked] at specification
      exact ⟨next, by simp [dependent_occurrence_shared.successor, lift, checked], by simpa using specification.2.1⟩

theorem write_tag_total (scratch : Scratch) (cursor : Usize) (tag : SiteTag) (meter : Meter)
    (valid : Cost.Valid meter) :
    ∃ result after next final,
      dependent_occurrence_shared.write_tag scratch cursor tag meter = ok (result, after, next, final) ∧
      Cost.Valid final ∧ final.remaining.val ≤ meter.remaining.val ∧
      final.work.spent.val + final.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      after.frames = scratch.frames ∧ after.tags.val.length = scratch.tags.val.length ∧
      (∀ earlier : Usize, earlier.val < cursor.val →
        dependent_occurrence_shared.tag_at after earlier = dependent_occurrence_shared.tag_at scratch earlier) ∧
      ((result = .Err .Capacity ∧ after = scratch ∧ next = cursor) ∨
        (result = .Err .Resource ∧ after = scratch ∧ next = cursor) ∨
        (result = .Ok () ∧ next.val = cursor.val + 1 ∧
          dependent_occurrence_shared.tag_at after cursor = ok (.Ok tag))) := by
  by_cases capacity : cursor.val < scratch.tags.val.length
  · have inside : ¬ cursor >= alloc.vec.Vec.len scratch.tags := by simpa using capacity
    by_cases empty : meter.remaining = 0#usize
    · refine ⟨.Err .Resource, scratch, cursor, meter, ?_, valid, Nat.le_refl _, rfl, rfl, rfl,
        by intro _ _; rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
      simp [dependent_occurrence_shared.write_tag, inside, Cost.tick_resource meter .TagWrite empty,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · obtain ⟨final, charged, finalValid, spent, remaining⟩ := Cost.tick_success meter .TagWrite valid (by scalar_tac)
      obtain ⟨after, written, frames, lookup, earlier⟩ := Evaluation.store_tag_overwrites_stale scratch cursor tag capacity
      have scalarBound : cursor.val < Usize.max := by have := scratch.tags.property; omega
      obtain ⟨next, advanced, nextValue⟩ := successor_success cursor scalarBound
      let prior := scratch.tags.val[cursor.val]
      have located : scratch.tags.val[cursor.val]? = some prior := by simp [prior, capacity]
      have same := Result.ok.inj (written.symm.trans (Evaluation.store_tag_exact scratch cursor tag prior located))
      have effect : after = { scratch with tags := scratch.tags.set cursor ⟨some tag⟩ } := congrArg Prod.snd same
      refine ⟨.Ok (), after, next, final, ?_, finalValid, by omega, by omega, frames,
        by rw [effect]; simp [alloc.vec.Vec.set], earlier, Or.inr (Or.inr ⟨rfl, nextValue, lookup⟩)⟩
      simp [dependent_occurrence_shared.write_tag, inside, charged, written, advanced,
        core.result.Result.Insts.CoreOpsTry.branch]
  · have outside : cursor >= alloc.vec.Vec.len scratch.tags := by simpa using Nat.le_of_not_lt capacity
    refine ⟨.Err .Capacity, scratch, cursor, meter, ?_, valid, Nat.le_refl _, rfl, rfl, rfl,
      by intro _ _; rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    simp [dependent_occurrence_shared.write_tag, outside]

theorem write_tag_success (scratch after : Scratch) (cursor next : Usize) (tag : SiteTag)
    (meter final : Meter) (valid : Cost.Valid meter)
    (returned : dependent_occurrence_shared.write_tag scratch cursor tag meter = ok (.Ok (), after, next, final)) :
    Cost.Valid final ∧ final.remaining.val ≤ meter.remaining.val ∧
      final.work.spent.val + final.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      next.val = cursor.val + 1 ∧ after.frames = scratch.frames ∧
      after.tags.val.length = scratch.tags.val.length ∧
      (∀ earlier : Usize, earlier.val < cursor.val →
        dependent_occurrence_shared.tag_at after earlier = dependent_occurrence_shared.tag_at scratch earlier) ∧
      dependent_occurrence_shared.tag_at after cursor = ok (.Ok tag) := by
  obtain ⟨result, buffer, position, account, actual, finalValid, bounded, conserved, frames, length, earlier, meaning⟩ :=
    write_tag_total scratch cursor tag meter valid
  have same := Result.ok.inj (returned.symm.trans actual)
  cases same
  rcases meaning with outside | resource | written
  · cases outside.1
  · cases resource.1
  · exact ⟨finalValid, bounded, conserved, written.2.1, frames, length, earlier, written.2.2⟩

private theorem tag_at_inversion (scratch : Scratch) (index : Usize) (tag : SiteTag)
    (returned : dependent_occurrence_shared.tag_at scratch index = ok (.Ok tag)) :
    scratch.tags.val[index.val]? = some ⟨some tag⟩ := by
  rw [Evaluation.tag_at_exact] at returned
  cases located : scratch.tags.val[index.val]? with
  | none => simp [located] at returned
  | some slot =>
      rcases slot with ⟨value⟩
      cases value with
      | none => simp [located] at returned
      | some previous =>
          simp [located] at returned
          subst previous
          rfl

private theorem StoredWord.snoc {scratch : Scratch} {first past : Usize} {word : List SiteTag}
    (stored : StoredWord scratch first past word) (tag : SiteTag) (meter final : Meter)
    (after : Scratch) (next : Usize) (valid : Cost.Valid meter)
    (returned : dependent_occurrence_shared.write_tag scratch past tag meter = ok (.Ok (), after, next, final)) :
    StoredWord after first next (word ++ [tag]) := by
  obtain ⟨_, _, _, advanced, _, length, earlier, written⟩ :=
    write_tag_success scratch after past next tag meter final valid returned
  have fresh := tag_at_inversion after past tag written
  have bound := (List.getElem?_eq_some_iff.mp fresh).1
  refine ⟨by simp only [List.length_append, List.length_singleton]; have := stored.length; omega, by omega, ?_⟩
  intro index
  by_cases before : index.val < word.length
  · have previousBound : past.val ≤ Usize.max := by scalar_tac
    have fits : first.val + index.val ≤ Usize.max := by have := stored.length; omega
    let coordinate : Usize := Usize.ofNatCore (first.val + index.val) (by scalar_tac)
    have located : coordinate.val = first.val + index.val := by simp [coordinate]
    have element : (word ++ [tag]).get index = word.get ⟨index.val, before⟩ := by
      simp [List.get_eq_getElem, before]
    have prior := stored.tag_at ⟨index.val, before⟩ coordinate located
    have retained := (earlier coordinate (by have := stored.length; omega)).trans prior
    have cell := tag_at_inversion after coordinate (word.get ⟨index.val, before⟩) retained
    rw [element]
    simpa only [located] using cell
  · have position : index.val = word.length := by
      have := index.isLt
      simp only [List.length_append, List.length_singleton] at this
      omega
    have element : (word ++ [tag]).get index = tag := by simp [List.get_eq_getElem, position]
    have coordinate : first.val + index.val = past.val := by have := stored.length; omega
    rw [coordinate, element]
    exact fresh

theorem read_input_available (input : OccSharedPathInput) (index : Usize) (tag : SiteTag)
    (meter : Meter) (valid : Cost.Valid meter) (present : inputAt input index.val = some tag) :
    ∃ result after, dependent_occurrence_shared.read_input input index meter = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (result = .Err .Resource ∨ result = .Ok tag) := by
  by_cases empty : meter.remaining = 0#usize
  · exact ⟨.Err .Resource, meter, Evaluation.read_input_resource input index meter empty,
      valid, Nat.le_refl _, rfl, Or.inl rfl⟩
  · obtain ⟨after, charged, afterValid, spent, remaining⟩ :=
      Cost.tick_success meter .Input valid (by scalar_tac)
    refine ⟨.Ok tag, after, ?_, afterValid, by omega, by omega, Or.inr rfl⟩
    cases input with
    | Word word =>
        rw [Evaluation.read_input_word word index meter after charged]
        change word.val[index.val]? = some tag at present
        simp [present]
    | Address tags =>
        rw [Evaluation.read_input_address tags index meter after charged]
        cases located : tags.val[index.val]? with
        | none => simp [inputAt, located] at present
        | some raw =>
            cases raw with
            | Stop => simp [inputAt, located] at present
            | Site actual =>
                have same : actual = tag := by simpa [inputAt, located] using present
                subst actual
                simp

private theorem StoredWord.take_left {scratch : Scratch} {first past : Usize}
    {left right : List SiteTag} (stored : StoredWord scratch first past (left ++ right))
    (middle : Usize) (length : middle.val = first.val + left.length) :
    StoredWord scratch first middle left := by
  refine ⟨length, ?_, ?_⟩
  · have all := stored.length
    simp only [List.length_append] at all
    have := stored.bounded
    omega
  · intro index
    have bounded : index.val < (left ++ right).length := by
      simp only [List.length_append]
      have := index.isLt
      omega
    have item : (left ++ right).get ⟨index.val, bounded⟩ = left.get index := by
      simp [List.get_eq_getElem, index.isLt]
    have cell := stored.lookup ⟨index.val, bounded⟩
    rw [item] at cell
    exact cell

private theorem copy_word_loop0_eq : dependent_occurrence_shared.copy_word_loop0 =
    dependent_occurrence_shared.copy_word_loop3 := rfl

private theorem copy_word_loop1_eq : dependent_occurrence_shared.copy_word_loop1 =
    dependent_occurrence_shared.copy_word_loop3 := rfl

private theorem copy_word_loop2_eq : dependent_occurrence_shared.copy_word_loop2 =
    dependent_occurrence_shared.copy_word_loop3 := rfl

private theorem StoredWord.copy_loop {scratch : Scratch} {first cursor : Usize}
    {retained : List SiteTag} (stored : StoredWord scratch first cursor retained)
    (input : OccSharedPathInput) (start finish : Usize) (word : List SiteTag)
    (reads : ReadsWord input start.val word) (endEq : finish.val = start.val + word.length)
    (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after final,
      dependent_occurrence_shared.copy_word_loop3 input finish scratch cursor meter start =
        ok (result, after, final) ∧
      Cost.Valid final ∧ final.remaining.val ≤ meter.remaining.val ∧
      final.work.spent.val + final.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      after.frames = scratch.frames ∧ after.tags.val.length = scratch.tags.val.length ∧
      StoredWord after first cursor retained ∧
      ((result = .Err .Resource ∨ result = .Err .Capacity) ∨
        ∃ next, result = .Ok next ∧ StoredWord after first next (retained ++ word)) := by
  let post (result : (core.result.Result Usize OccSharedError) × Scratch × Meter) : Prop :=
    Cost.Valid result.2.2 ∧ result.2.2.remaining.val ≤ meter.remaining.val ∧
      result.2.2.work.spent.val + result.2.2.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      result.2.1.frames = scratch.frames ∧ result.2.1.tags.val.length = scratch.tags.val.length ∧
      StoredWord result.2.1 first cursor retained ∧
      ((result.1 = .Err .Resource ∨ result.1 = .Err .Capacity) ∨
        ∃ next, result.1 = .Ok next ∧ StoredWord result.2.1 first next (retained ++ word))
  let invariant (state : Scratch × Usize × Meter × Usize) : Prop :=
    Cost.Valid state.2.2.1 ∧ state.2.2.1.remaining.val ≤ meter.remaining.val ∧
      state.2.2.1.work.spent.val + state.2.2.1.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      state.1.frames = scratch.frames ∧ state.1.tags.val.length = scratch.tags.val.length ∧
      ∃ copied pending : List SiteTag, word = copied ++ pending ∧
        ReadsWord input state.2.2.2.val pending ∧
        finish.val = state.2.2.2.val + pending.length ∧
        StoredWord state.1 first state.2.1 (retained ++ copied)
  have specification : dependent_occurrence_shared.copy_word_loop3 input finish scratch cursor meter start ⦃ post ⦄ := by
    unfold dependent_occurrence_shared.copy_word_loop3
    apply loop.spec_decr_nat (inv := invariant) (measure := fun (_, _, _, index) => finish.val - index.val)
    · rintro ⟨buffer, position, current, index⟩
        ⟨currentValid, currentBound, currentCost, frames, length, copied, pending, split, pendingReads,
          pendingEnd, represented⟩
      have prior := represented.take_left cursor stored.length
      dsimp only at currentValid currentBound currentCost frames length pendingReads pendingEnd represented prior
      dsimp only
      by_cases ended : index >= finish
      · have past : finish.val ≤ index.val := by simpa using ended
        have empty : pending = [] := List.eq_nil_iff_length_eq_zero.mpr (by omega)
        have complete : word = copied := by simpa [empty] using split
        have returned : dependent_occurrence_shared.copy_word_loop3.body input finish buffer position current index =
            ok (ControlFlow.done (.Ok position, buffer, current)) := by
          simp [dependent_occurrence_shared.copy_word_loop3.body, ended]
        rw [returned]
        simp only [spec_ok]
        change post (.Ok position, buffer, current)
        dsimp only [post]
        exact ⟨currentValid, currentBound, currentCost, frames, length, prior,
          Or.inr ⟨position, rfl, by simpa [complete] using represented⟩⟩
      · have inside : index.val < finish.val := by simpa using Nat.lt_of_not_ge ended
        cases pending with
        | nil => simp only [List.length_nil, Nat.add_zero] at pendingEnd; omega
        | cons head tail =>
          have headRead : inputAt input index.val = some head := by
            simpa using pendingReads ⟨0, by simp⟩
          obtain ⟨readResult, readMeter, read, readValid, readBound, readCost, readMeaning⟩ :=
            read_input_available input index head current currentValid headRead
          rcases readMeaning with resource | found
          · have returned : dependent_occurrence_shared.copy_word_loop3.body input finish buffer position current index =
                ok (ControlFlow.done (.Err .Resource, buffer, readMeter)) := by
              simp [dependent_occurrence_shared.copy_word_loop3.body, ended, read, resource,
                core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
            rw [returned]
            simp only [spec_ok]
            change post (.Err .Resource, buffer, readMeter)
            dsimp only [post]
            exact ⟨readValid, by omega, readCost.trans currentCost, frames, length, prior,
              Or.inl (Or.inl rfl)⟩
          · obtain ⟨writeResult, written, next, final, write, finalValid, writeBound, writeCost,
              writeFrames, writeLength, _, writeMeaning⟩ := write_tag_total buffer position head readMeter readValid
            rcases writeMeaning with capacity | resource | success
            · rcases capacity with ⟨capacityResult, sameBuffer, sameCursor⟩
              rw [capacityResult, sameBuffer, sameCursor] at write
              have returned : dependent_occurrence_shared.copy_word_loop3.body input finish buffer position current index =
                  ok (ControlFlow.done (.Err .Capacity, buffer, final)) := by
                simp [dependent_occurrence_shared.copy_word_loop3.body, ended, read, found, write,
                  core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
              rw [returned]
              simp only [spec_ok]
              change post (.Err .Capacity, buffer, final)
              dsimp only [post]
              exact ⟨finalValid, by omega, writeCost.trans (readCost.trans currentCost), frames, length, prior,
                Or.inl (Or.inr rfl)⟩
            · rcases resource with ⟨resourceResult, sameBuffer, sameCursor⟩
              rw [resourceResult, sameBuffer, sameCursor] at write
              have returned : dependent_occurrence_shared.copy_word_loop3.body input finish buffer position current index =
                  ok (ControlFlow.done (.Err .Resource, buffer, final)) := by
                simp [dependent_occurrence_shared.copy_word_loop3.body, ended, read, found, write,
                  core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
              rw [returned]
              simp only [spec_ok]
              change post (.Err .Resource, buffer, final)
              dsimp only [post]
              exact ⟨finalValid, by omega, writeCost.trans (readCost.trans currentCost), frames, length, prior,
                Or.inl (Or.inl rfl)⟩
            · rcases success with ⟨rfl, advanced, _⟩
              obtain ⟨nextInput, increment, nextValue⟩ := spec_imp_exists
                (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
              have nextVal : nextInput.val = index.val + 1 := by simpa using nextValue
              have returned : dependent_occurrence_shared.copy_word_loop3.body input finish buffer position current index =
                  ok (ControlFlow.cont (written, next, final, nextInput)) := by
                simp [dependent_occurrence_shared.copy_word_loop3.body, ended, read, found, write, increment,
                  core.result.Result.Insts.CoreOpsTry.branch]
              rw [returned]
              simp only [spec_ok]
              change invariant (written, next, final, nextInput) ∧
                finish.val - nextInput.val < finish.val - index.val
              dsimp only [invariant]
              refine ⟨⟨finalValid, by omega, writeCost.trans (readCost.trans currentCost),
                writeFrames.trans frames, writeLength.trans length, copied ++ [head], tail,
                by simpa [List.append_assoc] using split, ?_, ?_, ?_⟩, by omega⟩
              · intro point
                have item := pendingReads ⟨point.val + 1, by simp⟩
                have coordinate : nextInput.val + point.val = index.val + (point.val + 1) := by omega
                rw [coordinate]
                simpa [List.get_eq_getElem] using item
              · simp only [List.length_cons] at pendingEnd
                omega
              · simpa only [List.append_assoc] using
                  represented.snoc head readMeter final written next readValid write
    · refine ⟨valid, Nat.le_refl _, rfl, rfl, rfl, [], word, by simp, reads, endEq, ?_⟩
      simpa using stored
  obtain ⟨⟨result, after, final⟩, returned, checked⟩ := spec_imp_exists specification
  exact ⟨result, after, final, returned, checked⟩

/-- Bulk copying extends the committed tag prefix. A refusal can leave writes
beyond that prefix; it preserves the prior committed cells and both capacities. -/
theorem copy_word_plain (input : OccSharedPathInput) (start finish : Usize)
    (scratch : Scratch) (cursor : Usize) (retained word : List SiteTag) (meter : Meter)
    (valid : Cost.Valid meter) (length : cursor.val = retained.length)
    (bounded : cursor.val ≤ scratch.tags.val.length)
    (cells : ∀ index : Fin retained.length,
      scratch.tags.val[index.val]? = some ⟨some (retained.get index)⟩)
    (reads : ∀ index : Fin word.length, inputAt input (start.val + index.val) = some (word.get index))
    (endEq : finish.val = start.val + word.length) :
    ∃ result after final,
      dependent_occurrence_shared.copy_word input start finish false scratch cursor meter = ok (result, after, final) ∧
      Cost.Valid final ∧ final.remaining.val ≤ meter.remaining.val ∧
      final.work.spent.val + final.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      after.frames = scratch.frames ∧ after.tags.val.length = scratch.tags.val.length ∧
      (∀ index : Fin retained.length, after.tags.val[index.val]? = some ⟨some (retained.get index)⟩) ∧
      ((result = .Err .Resource ∨ result = .Err .Capacity) ∨
        ∃ next, result = .Ok next ∧ next.val = (retained ++ word).length ∧
          next.val ≤ after.tags.val.length ∧
          ∀ index : Fin (retained ++ word).length,
            after.tags.val[index.val]? = some ⟨some ((retained ++ word).get index)⟩) := by
  have stored : StoredWord scratch 0#usize cursor retained :=
    ⟨by simpa using length, bounded, by intro index; simpa using cells index⟩
  obtain ⟨result, after, final, returned, finalValid, remaining, conserved, frames, capacity, prior, meaning⟩ :=
    stored.copy_loop input start finish word reads endEq meter valid
  refine ⟨result, after, final, ?_, finalValid, remaining, conserved, frames, capacity,
    by intro index; simpa using prior.lookup index, ?_⟩
  · simpa [dependent_occurrence_shared.copy_word] using returned
  · rcases meaning with refused | ⟨next, resultEq, complete⟩
    · exact Or.inl refused
    · exact Or.inr ⟨next, resultEq, by simpa using complete.length, complete.bounded,
        by intro index; simpa using complete.lookup index⟩

private structure Copied (scratch : Scratch) (first cursor : Usize) (retained produced : List SiteTag)
    (meter : Meter) (result : core.result.Result Usize OccSharedError) (after : Scratch) (final : Meter) : Prop where
  valid : Cost.Valid final
  remaining : final.remaining.val ≤ meter.remaining.val
  conserved : final.work.spent.val + final.remaining.val = meter.work.spent.val + meter.remaining.val
  frames : after.frames = scratch.frames
  capacity : after.tags.val.length = scratch.tags.val.length
  prior : StoredWord after first cursor retained
  outcome : (result = .Err .Resource ∨ result = .Err .Capacity) ∨
    ∃ next, result = .Ok next ∧ StoredWord after first next (retained ++ produced)

private theorem Copied.before_meter {scratch after : Scratch} {first cursor : Usize}
    {retained produced : List SiteTag} {meter final : Meter} {result : core.result.Result Usize OccSharedError}
    (checked : Copied scratch first cursor retained produced meter result after final) (previous : Meter)
    (remaining : meter.remaining.val ≤ previous.remaining.val)
    (conserved : meter.work.spent.val + meter.remaining.val = previous.work.spent.val + previous.remaining.val) :
    Copied scratch first cursor retained produced previous result after final :=
  ⟨checked.valid, Nat.le_trans checked.remaining remaining, checked.conserved.trans conserved,
    checked.frames, checked.capacity, checked.prior, checked.outcome⟩

private theorem StoredWord.refused {scratch : Scratch} {first cursor : Usize} {retained : List SiteTag}
    (stored : StoredWord scratch first cursor retained) (produced : List SiteTag) (meter final : Meter)
    (valid : Cost.Valid final) (remaining : final.remaining.val ≤ meter.remaining.val)
    (conserved : final.work.spent.val + final.remaining.val = meter.work.spent.val + meter.remaining.val)
    (error : OccSharedError) (allowed : error = .Resource ∨ error = .Capacity) :
    Copied scratch first cursor retained produced meter (.Err error) scratch final := by
  refine ⟨valid, remaining, conserved, rfl, rfl, stored, Or.inl ?_⟩
  rcases allowed with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem Copied.prepend {scratch written after : Scratch} {first cursor next : Usize}
    {retained word : List SiteTag} {meter writeMeter final : Meter}
    {result : core.result.Result Usize OccSharedError} (tag : SiteTag)
    (tail : Copied written first next (retained ++ [tag]) word writeMeter result after final)
    (stored : StoredWord scratch first cursor retained) (valid : Cost.Valid meter)
    (returned : dependent_occurrence_shared.write_tag scratch cursor tag meter = ok (.Ok (), written, next, writeMeter)) :
    Copied scratch first cursor retained (tag :: word) meter result after final := by
  obtain ⟨_, remaining, conserved, _, frames, capacity, _, _⟩ :=
    write_tag_success scratch written cursor next tag meter writeMeter valid returned
  refine ⟨tail.valid, Nat.le_trans tail.remaining remaining, tail.conserved.trans conserved,
    tail.frames.trans frames, tail.capacity.trans capacity, tail.prior.take_left cursor stored.length, ?_⟩
  rcases tail.outcome with refused | ⟨position, resultEq, complete⟩
  · exact Or.inl refused
  · exact Or.inr ⟨position, resultEq, by simpa [List.append_assoc] using complete⟩

private theorem StoredWord.write_once {scratch : Scratch} {first cursor : Usize} {retained : List SiteTag}
    (stored : StoredWord scratch first cursor retained) (tag : SiteTag) (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result written next final,
      dependent_occurrence_shared.write_tag scratch cursor tag meter = ok (result, written, next, final) ∧
      Cost.Valid final ∧ final.remaining.val ≤ meter.remaining.val ∧
      final.work.spent.val + final.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      ((∃ error, (error = .Resource ∨ error = .Capacity) ∧ result = .Err error ∧
          written = scratch ∧ next = cursor) ∨
        (result = .Ok () ∧ StoredWord written first next (retained ++ [tag]))) := by
  obtain ⟨result, written, next, final, returned, finalValid, remaining, conserved, _, _, _, meaning⟩ :=
    write_tag_total scratch cursor tag meter valid
  refine ⟨result, written, next, final, returned, finalValid, remaining, conserved, ?_⟩
  rcases meaning with ⟨resultEq, sameBuffer, sameCursor⟩ | ⟨resultEq, sameBuffer, sameCursor⟩ | ⟨resultEq, _, _⟩
  · exact Or.inl ⟨.Capacity, Or.inr rfl, resultEq, sameBuffer, sameCursor⟩
  · exact Or.inl ⟨.Resource, Or.inl rfl, resultEq, sameBuffer, sameCursor⟩
  · exact Or.inr ⟨resultEq, stored.snoc tag meter final written next valid (by simpa [resultEq] using returned)⟩

private theorem StoredWord.copy_tail {scratch : Scratch} {first cursor : Usize} {retained : List SiteTag}
    (stored : StoredWord scratch first cursor retained) (input : OccSharedPathInput)
    (start finish : Usize) (word : List SiteTag) (reads : ReadsWord input start.val word)
    (endEq : finish.val = start.val + word.length) (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after final,
      dependent_occurrence_shared.copy_word_loop3 input finish scratch cursor meter start = ok (result, after, final) ∧
      Copied scratch first cursor retained word meter result after final := by
  obtain ⟨result, after, final, returned, finalValid, remaining, conserved, frames, capacity, prior, meaning⟩ :=
    stored.copy_loop input start finish word reads endEq meter valid
  exact ⟨result, after, final, returned, ⟨finalValid, remaining, conserved, frames, capacity, prior, meaning⟩⟩

private theorem ReadsWord.tail {input : OccSharedPathInput} {start next : Nat} {head : SiteTag} {word : List SiteTag}
    (reads : ReadsWord input start (head :: word)) (advanced : next = start + 1) : ReadsWord input next word := by
  intro index
  have item := reads ⟨index.val + 1, by simp⟩
  have coordinate : next + index.val = start + (index.val + 1) := by omega
  rw [coordinate]
  simpa [List.get_eq_getElem] using item

private theorem StoredWord.copy_head_left {scratch : Scratch} {first cursor : Usize} {retained : List SiteTag}
    (stored : StoredWord scratch first cursor retained) (input : OccSharedPathInput)
    (start finish : Usize) (tail : List SiteTag) (reads : ReadsWord input start.val (.Left :: tail))
    (endEq : finish.val = start.val + (.Left :: tail).length) (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after final,
      dependent_occurrence_shared.copy_word input start finish true scratch cursor meter = ok (result, after, final) ∧
      Copied scratch first cursor retained (.Left :: .Left :: tail) meter result after final := by
  have headRead : inputAt input start.val = some .Left := by simpa using reads ⟨0, by simp⟩
  obtain ⟨readResult, readMeter, read, readValid, readBound, readCost, readMeaning⟩ :=
    read_input_available input start .Left meter valid headRead
  rcases readMeaning with resource | found
  · refine ⟨.Err .Resource, scratch, readMeter, ?_,
      stored.refused _ meter readMeter readValid readBound readCost .Resource (Or.inl rfl)⟩
    simp [dependent_occurrence_shared.copy_word, read, resource, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · obtain ⟨writeResult, written, next, writeMeter, write, writeValid, writeBound, writeCost, writeMeaning⟩ :=
      stored.write_once .Left readMeter readValid
    rcases writeMeaning with ⟨error, allowed, resultEq, sameBuffer, sameCursor⟩ | ⟨resultEq, represented⟩
    · rw [resultEq, sameBuffer, sameCursor] at write
      refine ⟨.Err error, scratch, writeMeter, ?_,
        (stored.refused _ readMeter writeMeter writeValid writeBound writeCost error allowed).before_meter
          meter readBound readCost⟩
      simp [dependent_occurrence_shared.copy_word, read, found, write, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · rw [resultEq] at write
      obtain ⟨secondResult, secondBuffer, secondCursor, secondMeter, secondWrite, secondValid,
        secondBound, secondCost, secondMeaning⟩ := represented.write_once .Left writeMeter writeValid
      rcases secondMeaning with ⟨error, allowed, secondEq, sameBuffer, sameCursor⟩ | ⟨secondEq, complete⟩
      · rw [secondEq, sameBuffer, sameCursor] at secondWrite
        refine ⟨.Err error, written, secondMeter, ?_,
          ((represented.refused (.Left :: tail) writeMeter secondMeter secondValid secondBound secondCost error allowed).prepend
            .Left stored readValid write).before_meter meter readBound readCost⟩
        simp [dependent_occurrence_shared.copy_word, read, found, write, secondWrite,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      · rw [secondEq] at secondWrite
        have finishBound : finish.val ≤ Usize.max := by scalar_tac
        obtain ⟨nextInput, increment, nextValue⟩ := successor_success start (by
          simp only [List.length_cons] at endEq
          omega)
        obtain ⟨result, after, final, copied, checked⟩ := complete.copy_tail input nextInput finish tail
          (reads.tail nextValue) (by simp only [List.length_cons] at endEq; omega) secondMeter secondValid
        refine ⟨result, after, final, ?_,
          ((checked.prepend .Left represented writeValid secondWrite).prepend .Left stored readValid write).before_meter
            meter readBound readCost⟩
        simp [dependent_occurrence_shared.copy_word, read, found, write, secondWrite, increment,
          copy_word_loop0_eq, copied, core.result.Result.Insts.CoreOpsTry.branch]

private theorem StoredWord.copy_head_middle {scratch : Scratch} {first cursor : Usize} {retained : List SiteTag}
    (stored : StoredWord scratch first cursor retained) (input : OccSharedPathInput)
    (start finish : Usize) (tail : List SiteTag) (reads : ReadsWord input start.val (.Right :: .Left :: tail))
    (endEq : finish.val = start.val + (.Right :: .Left :: tail).length) (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after final,
      dependent_occurrence_shared.copy_word input start finish true scratch cursor meter = ok (result, after, final) ∧
      Copied scratch first cursor retained (.Left :: .Right :: tail) meter result after final := by
  have headRead : inputAt input start.val = some .Right := by simpa using reads ⟨0, by simp⟩
  obtain ⟨readResult, readMeter, read, readValid, readBound, readCost, readMeaning⟩ :=
    read_input_available input start .Right meter valid headRead
  rcases readMeaning with resource | found
  · refine ⟨.Err .Resource, scratch, readMeter, ?_,
      stored.refused _ meter readMeter readValid readBound readCost .Resource (Or.inl rfl)⟩
    simp [dependent_occurrence_shared.copy_word, read, resource, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · have finishBound : finish.val ≤ Usize.max := by scalar_tac
    obtain ⟨middle, advanceFirst, middleValue⟩ := successor_success start (by
      simp only [List.length_cons] at endEq
      omega)
    have middleReads := reads.tail middleValue
    have secondRead : inputAt input middle.val = some .Left := by simpa using middleReads ⟨0, by simp⟩
    obtain ⟨secondResult, secondMeter, readSecond, secondValid, secondBound, secondCost, secondMeaning⟩ :=
      read_input_available input middle .Left readMeter readValid secondRead
    have inputBound : secondMeter.remaining.val ≤ meter.remaining.val := Nat.le_trans secondBound readBound
    have inputCost := secondCost.trans readCost
    rcases secondMeaning with resourceSecond | foundSecond
    · refine ⟨.Err .Resource, scratch, secondMeter, ?_,
        stored.refused _ meter secondMeter secondValid inputBound inputCost .Resource (Or.inl rfl)⟩
      simp [dependent_occurrence_shared.copy_word, read, found, advanceFirst, readSecond, resourceSecond,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · obtain ⟨writeResult, written, next, writeMeter, write, writeValid, writeBound, writeCost, writeMeaning⟩ :=
        stored.write_once .Left secondMeter secondValid
      rcases writeMeaning with ⟨error, allowed, resultEq, sameBuffer, sameCursor⟩ | ⟨resultEq, represented⟩
      · rw [resultEq, sameBuffer, sameCursor] at write
        refine ⟨.Err error, scratch, writeMeter, ?_,
          (stored.refused _ secondMeter writeMeter writeValid writeBound writeCost error allowed).before_meter
            meter inputBound inputCost⟩
        simp [dependent_occurrence_shared.copy_word, read, found, advanceFirst, readSecond, foundSecond, write,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      · rw [resultEq] at write
        obtain ⟨lastResult, lastBuffer, lastCursor, lastMeter, lastWrite, lastValid,
          lastBound, lastCost, lastMeaning⟩ := represented.write_once .Right writeMeter writeValid
        rcases lastMeaning with ⟨error, allowed, lastEq, sameBuffer, sameCursor⟩ | ⟨lastEq, complete⟩
        · rw [lastEq, sameBuffer, sameCursor] at lastWrite
          refine ⟨.Err error, written, lastMeter, ?_,
            ((represented.refused (.Right :: tail) writeMeter lastMeter lastValid lastBound lastCost error allowed).prepend
              .Left stored secondValid write).before_meter meter inputBound inputCost⟩
          simp [dependent_occurrence_shared.copy_word, read, found, advanceFirst, readSecond, foundSecond, write,
            lastWrite, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        · rw [lastEq] at lastWrite
          obtain ⟨nextInput, advanceSecond, nextValue⟩ := successor_success middle (by
            simp only [List.length_cons] at endEq
            omega)
          obtain ⟨result, after, final, copied, checked⟩ := complete.copy_tail input nextInput finish tail
            (middleReads.tail nextValue) (by simp only [List.length_cons] at endEq; omega) lastMeter lastValid
          refine ⟨result, after, final, ?_,
            ((checked.prepend .Right represented writeValid lastWrite).prepend .Left stored secondValid write).before_meter
              meter inputBound inputCost⟩
          simp [dependent_occurrence_shared.copy_word, read, found, advanceFirst, readSecond, foundSecond, write,
            lastWrite, advanceSecond, copy_word_loop1_eq, copied, core.result.Result.Insts.CoreOpsTry.branch]

private theorem StoredWord.copy_head_right {scratch : Scratch} {first cursor : Usize} {retained : List SiteTag}
    (stored : StoredWord scratch first cursor retained) (input : OccSharedPathInput)
    (start finish : Usize) (tail : List SiteTag) (reads : ReadsWord input start.val (.Right :: .Right :: tail))
    (endEq : finish.val = start.val + (.Right :: .Right :: tail).length) (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after final,
      dependent_occurrence_shared.copy_word input start finish true scratch cursor meter = ok (result, after, final) ∧
      Copied scratch first cursor retained (.Right :: tail) meter result after final := by
  have headRead : inputAt input start.val = some .Right := by simpa using reads ⟨0, by simp⟩
  obtain ⟨readResult, readMeter, read, readValid, readBound, readCost, readMeaning⟩ :=
    read_input_available input start .Right meter valid headRead
  rcases readMeaning with resource | found
  · refine ⟨.Err .Resource, scratch, readMeter, ?_,
      stored.refused _ meter readMeter readValid readBound readCost .Resource (Or.inl rfl)⟩
    simp [dependent_occurrence_shared.copy_word, read, resource, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · have finishBound : finish.val ≤ Usize.max := by scalar_tac
    obtain ⟨middle, advanceFirst, middleValue⟩ := successor_success start (by
      simp only [List.length_cons] at endEq
      omega)
    have middleReads := reads.tail middleValue
    have secondRead : inputAt input middle.val = some .Right := by simpa using middleReads ⟨0, by simp⟩
    obtain ⟨secondResult, secondMeter, readSecond, secondValid, secondBound, secondCost, secondMeaning⟩ :=
      read_input_available input middle .Right readMeter readValid secondRead
    have inputBound : secondMeter.remaining.val ≤ meter.remaining.val := Nat.le_trans secondBound readBound
    have inputCost := secondCost.trans readCost
    rcases secondMeaning with resourceSecond | foundSecond
    · refine ⟨.Err .Resource, scratch, secondMeter, ?_,
        stored.refused _ meter secondMeter secondValid inputBound inputCost .Resource (Or.inl rfl)⟩
      simp [dependent_occurrence_shared.copy_word, read, found, advanceFirst, readSecond, resourceSecond,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · obtain ⟨writeResult, written, next, writeMeter, write, writeValid, writeBound, writeCost, writeMeaning⟩ :=
        stored.write_once .Right secondMeter secondValid
      rcases writeMeaning with ⟨error, allowed, resultEq, sameBuffer, sameCursor⟩ | ⟨resultEq, represented⟩
      · rw [resultEq, sameBuffer, sameCursor] at write
        refine ⟨.Err error, scratch, writeMeter, ?_,
          (stored.refused _ secondMeter writeMeter writeValid writeBound writeCost error allowed).before_meter
            meter inputBound inputCost⟩
        simp [dependent_occurrence_shared.copy_word, read, found, advanceFirst, readSecond, foundSecond, write,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      · rw [resultEq] at write
        obtain ⟨nextInput, advanceSecond, nextValue⟩ := successor_success middle (by
          simp only [List.length_cons] at endEq
          omega)
        obtain ⟨result, after, final, copied, checked⟩ := represented.copy_tail input nextInput finish tail
          (middleReads.tail nextValue) (by simp only [List.length_cons] at endEq; omega) writeMeter writeValid
        refine ⟨result, after, final, ?_,
          (checked.prepend .Right stored secondValid write).before_meter meter inputBound inputCost⟩
        simp [dependent_occurrence_shared.copy_word, read, found, advanceFirst, readSecond, foundSecond, write,
          advanceSecond, copy_word_loop2_eq, copied, core.result.Result.Insts.CoreOpsTry.branch]

private theorem mapped_left (word : List SiteTag) (tail : List SharedSource.SiteTag)
    (meaning : word.map Maps.siteTag = .left :: tail) :
    ∃ rest, word = .Left :: rest ∧ rest.map Maps.siteTag = tail := by
  cases word with
  | nil => simp at meaning
  | cons head rest =>
      cases head with
      | Left => exact ⟨rest, rfl, by simpa [Maps.siteTag] using meaning⟩
      | Right | Gate | Capture _ | Emit => simp [Maps.siteTag] at meaning

private theorem mapped_right (word : List SiteTag) (tail : List SharedSource.SiteTag)
    (meaning : word.map Maps.siteTag = .right :: tail) :
    ∃ rest, word = .Right :: rest ∧ rest.map Maps.siteTag = tail := by
  cases word with
  | nil => simp at meaning
  | cons head rest =>
      cases head with
      | Right => exact ⟨rest, rfl, by simpa [Maps.siteTag] using meaning⟩
      | Left | Gate | Capture _ | Emit => simp [Maps.siteTag] at meaning

private theorem StoredWord.copy_head_site {scratch : Scratch} {first cursor : Usize} {retained : List SiteTag}
    (stored : StoredWord scratch first cursor retained) (input : OccSharedPathInput)
    (start finish : Usize) (word : List SiteTag) (reads : ReadsWord input start.val word)
    (endEq : finish.val = start.val + word.length) (meter : Meter) (valid : Cost.Valid meter)
    (left middle right : Scheduled.Code) (site : Scheduled.Site (.choice left (.choice middle right)))
    (meaning : word.map Maps.siteTag = SharedSource.siteWord site) :
    ∃ result after final canonical,
      dependent_occurrence_shared.copy_word input start finish true scratch cursor meter = ok (result, after, final) ∧
      Copied scratch first cursor retained canonical meter result after final ∧
      canonical.map Maps.siteTag = SharedSource.siteWord
        ((Scheduled.Code.choice (.choice left middle) right).reassociateSites.symm site) := by
  cases site with
  | left inner =>
      obtain ⟨tail, rfl, tailMeaning⟩ := mapped_left word _ meaning
      obtain ⟨result, after, final, returned, checked⟩ :=
        stored.copy_head_left input start finish tail reads endEq meter valid
      refine ⟨result, after, final, .Left :: .Left :: tail, returned, checked, ?_⟩
      change .left :: .left :: tail.map Maps.siteTag = .left :: .left :: SharedSource.siteWord inner
      rw [tailMeaning]
  | right inner =>
      obtain ⟨remaining, rfl, remainingMeaning⟩ := mapped_right word _ meaning
      cases inner with
      | left inner =>
          obtain ⟨tail, rfl, tailMeaning⟩ := mapped_left remaining _ remainingMeaning
          obtain ⟨result, after, final, returned, checked⟩ :=
            stored.copy_head_middle input start finish tail reads endEq meter valid
          refine ⟨result, after, final, .Left :: .Right :: tail, returned, checked, ?_⟩
          change .left :: .right :: tail.map Maps.siteTag = .left :: .right :: SharedSource.siteWord inner
          rw [tailMeaning]
      | right inner =>
          obtain ⟨tail, rfl, tailMeaning⟩ := mapped_right remaining _ remainingMeaning
          obtain ⟨result, after, final, returned, checked⟩ :=
            stored.copy_head_right input start finish tail reads endEq meter valid
          refine ⟨result, after, final, .Right :: tail, returned, checked, ?_⟩
          change .right :: tail.map Maps.siteTag = .right :: SharedSource.siteWord inner
          rw [tailMeaning]

/-- The generated head copy stores the existing inverse reassociation site's
word, including its full tail. Refusal retains every previously committed cell. -/
theorem copy_word_head_site (input : OccSharedPathInput) (start finish : Usize)
    (scratch : Scratch) (cursor : Usize) (retained word : List SiteTag) (meter : Meter)
    (valid : Cost.Valid meter) (length : cursor.val = retained.length)
    (bounded : cursor.val ≤ scratch.tags.val.length)
    (cells : ∀ index : Fin retained.length,
      scratch.tags.val[index.val]? = some ⟨some (retained.get index)⟩)
    (reads : ∀ index : Fin word.length, inputAt input (start.val + index.val) = some (word.get index))
    (endEq : finish.val = start.val + word.length)
    (left middle right : Scheduled.Code) (site : Scheduled.Site (.choice left (.choice middle right)))
    (meaning : word.map Maps.siteTag = SharedSource.siteWord site) :
    ∃ result after final canonical,
      dependent_occurrence_shared.copy_word input start finish true scratch cursor meter = ok (result, after, final) ∧
      Cost.Valid final ∧ final.remaining.val ≤ meter.remaining.val ∧
      final.work.spent.val + final.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      after.frames = scratch.frames ∧ after.tags.val.length = scratch.tags.val.length ∧
      (∀ index : Fin retained.length, after.tags.val[index.val]? = some ⟨some (retained.get index)⟩) ∧
      canonical.map Maps.siteTag = SharedSource.siteWord
        ((Scheduled.Code.choice (.choice left middle) right).reassociateSites.symm site) ∧
      ((result = .Err .Resource ∨ result = .Err .Capacity) ∨
        ∃ next, result = .Ok next ∧ next.val = (retained ++ canonical).length ∧
          next.val ≤ after.tags.val.length ∧
          ∀ index : Fin (retained ++ canonical).length,
            after.tags.val[index.val]? = some ⟨some ((retained ++ canonical).get index)⟩) := by
  have stored : StoredWord scratch 0#usize cursor retained :=
    ⟨by simpa using length, bounded, by intro index; simpa using cells index⟩
  obtain ⟨result, after, final, canonical, returned, checked, canonicalMeaning⟩ :=
    stored.copy_head_site input start finish word reads endEq meter valid left middle right site meaning
  refine ⟨result, after, final, canonical, returned, checked.valid, checked.remaining, checked.conserved,
    checked.frames, checked.capacity, by intro index; simpa using checked.prior.lookup index, canonicalMeaning, ?_⟩
  rcases checked.outcome with refused | ⟨next, resultEq, complete⟩
  · exact Or.inl refused
  · exact Or.inr ⟨next, resultEq, by simpa using complete.length, complete.bounded,
      by intro index; simpa using complete.lookup index⟩

private theorem StoredWord.case_equal {scratch : Scratch} {first last : Usize} {represented : List SiteTag}
    (stored : StoredWord scratch first last represented) (word : alloc.vec.Vec SiteTag)
    (length : word.val.length = represented.length) (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after,
      dependent_occurrence_shared.case_word_equal word scratch first meter = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (result = .Err .Resource ∨ result = .Ok (decide (word.val.map Maps.siteTag = represented.map Maps.siteTag))) ∧
      after.work.spent.val ≤ meter.work.spent.val + word.val.length ∧
      (result = .Ok true → after.work.spent.val = meter.work.spent.val + word.val.length) := by
  let post (result : (core.result.Result Bool OccSharedError) × Meter) : Prop :=
    Cost.Valid result.2 ∧ result.2.remaining.val ≤ meter.remaining.val ∧
      result.2.work.spent.val + result.2.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (result.1 = .Err .Resource ∨ result.1 = .Ok (decide (word.val.map Maps.siteTag = represented.map Maps.siteTag))) ∧
      result.2.work.spent.val ≤ meter.work.spent.val + word.val.length ∧
      (result.1 = .Ok true → result.2.work.spent.val = meter.work.spent.val + word.val.length)
  let invariant (state : Meter × Usize) : Prop :=
    Cost.Valid state.1 ∧ state.1.remaining.val ≤ meter.remaining.val ∧
      state.1.work.spent.val + state.1.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      state.2.val ≤ word.val.length ∧ state.1.work.spent.val = meter.work.spent.val + state.2.val ∧
      ∀ index : Fin word.val.length, index.val < state.2.val →
        Maps.siteTag (word.val.get index) = Maps.siteTag (represented.get ⟨index.val, by omega⟩)
  have specification : dependent_occurrence_shared.case_word_equal word scratch first meter ⦃ post ⦄ := by
    unfold dependent_occurrence_shared.case_word_equal dependent_occurrence_shared.case_word_equal_loop
    apply loop.spec_decr_nat (inv := invariant) (measure := fun (_, position) => word.val.length - position.val)
    · rintro ⟨current, position⟩ ⟨currentValid, currentBound, currentCost, positionBound, currentSpent, prior⟩
      dsimp only at currentValid currentBound currentCost positionBound currentSpent prior
      dsimp only
      by_cases ended : position >= alloc.vec.Vec.len word
      · have past : word.val.length ≤ position.val := by simpa using ended
        have same : word.val.map Maps.siteTag = represented.map Maps.siteTag := by
          apply List.ext_getElem (by simp [length])
          intro index leftBound rightBound
          have bound : index < word.val.length := by simpa using leftBound
          simpa [List.get_eq_getElem] using prior ⟨index, bound⟩ (by omega)
        have returned : dependent_occurrence_shared.case_word_equal_loop.body word scratch first current position =
            ok (ControlFlow.done (.Ok true, current)) := by
          simp [dependent_occurrence_shared.case_word_equal_loop.body, ended]
        rw [returned]
        simp only [spec_ok]
        change post (.Ok true, current)
        dsimp only [post]
        exact ⟨currentValid, currentBound, currentCost, Or.inr (by simp [same]), by omega, by intro _; omega⟩
      · have inside : position.val < word.val.length := by simpa using Nat.lt_of_not_ge ended
        by_cases empty : current.remaining = 0#usize
        · have returned : dependent_occurrence_shared.case_word_equal_loop.body word scratch first current position =
              ok (ControlFlow.done (.Err .Resource, current)) := by
            simp [dependent_occurrence_shared.case_word_equal_loop.body, ended,
              Cost.tick_resource current .KeyTag empty, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
          rw [returned]
          simp only [spec_ok]
          change post (.Err .Resource, current)
          dsimp only [post]
          exact ⟨currentValid, currentBound, currentCost, Or.inl rfl, by omega, by intro impossible; cases impossible⟩
        · obtain ⟨after, charged, afterValid, spent, remaining⟩ :=
            Cost.tick_success current .KeyTag currentValid (by scalar_tac)
          obtain ⟨tag, fetched, tagValue⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec word position inside)
          subst tag
          have selectedBound : position.val < represented.length := by omega
          have lastBound : last.val ≤ Usize.max := by scalar_tac
          have tagPosition : first.val + position.val < last.val := by have := stored.length; omega
          obtain ⟨coordinate, located, coordinateValue⟩ := spec_imp_exists
            (Usize.add_spec (x := first) (y := position) (by omega))
          have coordinateVal : coordinate.val = first.val + position.val := by simpa using coordinateValue
          have selected := stored.tag_at ⟨position.val, selectedBound⟩ coordinate coordinateVal
          by_cases agrees : Maps.siteTag word.val[position.val] = Maps.siteTag (represented.get ⟨position.val, selectedBound⟩)
          · obtain ⟨next, advanced, nextValue⟩ := spec_imp_exists
              (Usize.add_spec (x := position) (y := 1#usize) (by have := word.property; scalar_tac))
            have nextVal : next.val = position.val + 1 := by simpa using nextValue
            have returned : dependent_occurrence_shared.case_word_equal_loop.body word scratch first current position =
                ok (ControlFlow.cont (after, next)) := by
              simp [dependent_occurrence_shared.case_word_equal_loop.body, ended, charged,
                alloc.vec.Vec.index_slice_index, fetched, located, selected, Evaluation.site_tag_equal_exact,
                agrees, advanced, core.result.Result.Insts.CoreOpsTry.branch]
            rw [returned]
            simp only [spec_ok]
            change invariant (after, next) ∧ word.val.length - next.val < word.val.length - position.val
            dsimp only [invariant]
            refine ⟨⟨afterValid, by omega, by omega, by omega, by omega, ?_⟩, by omega⟩
            intro point before
            by_cases earlier : point.val < position.val
            · exact prior point earlier
            · have same : point.val = position.val := by omega
              simpa [List.get_eq_getElem, same] using agrees
          · have unequal : word.val.map Maps.siteTag ≠ represented.map Maps.siteTag := by
              intro same
              have pointwise := congrArg (fun items : List SharedSource.SiteTag => items[position.val]?) same
              have sameTag : Maps.siteTag word.val[position.val] =
                  Maps.siteTag (represented.get ⟨position.val, selectedBound⟩) := by
                simpa [inside, selectedBound, List.get_eq_getElem] using pointwise
              exact agrees sameTag
            have different : Maps.siteTag word.val[position.val] ≠ Maps.siteTag represented[position.val] := by
              simpa only [List.get_eq_getElem] using agrees
            have returned : dependent_occurrence_shared.case_word_equal_loop.body word scratch first current position =
                ok (ControlFlow.done (.Ok false, after)) := by
              simp [dependent_occurrence_shared.case_word_equal_loop.body, ended, charged,
                alloc.vec.Vec.index_slice_index, fetched, located, selected, Evaluation.site_tag_equal_exact,
                different, core.result.Result.Insts.CoreOpsTry.branch]
            rw [returned]
            simp only [spec_ok]
            change post (.Ok false, after)
            dsimp only [post]
            exact ⟨afterValid, by omega, by omega, Or.inr (by simp [unequal]), by omega,
              by intro impossible; cases impossible⟩
    · refine ⟨valid, Nat.le_refl _, rfl, by simp, by simp, ?_⟩
      intro _ impossible
      simp at impossible
  obtain ⟨⟨result, after⟩, returned, checked⟩ := spec_imp_exists specification
  exact ⟨result, after, returned, checked⟩

/-- Comparing a route key reads only its retained finite tag window. Each
comparison costs one explicit KeyTag charge, including a refused prefix's work. -/
theorem case_word_equal_exact (word : alloc.vec.Vec SiteTag) (scratch : Scratch) (first last : Usize)
    (represented : List SiteTag) (meter : Meter) (valid : Cost.Valid meter)
    (length : last.val = first.val + represented.length) (bounded : last.val ≤ scratch.tags.val.length)
    (cells : ∀ index : Fin represented.length,
      scratch.tags.val[first.val + index.val]? = some ⟨some (represented.get index)⟩)
    (sameLength : word.val.length = represented.length) :
    ∃ result after,
      dependent_occurrence_shared.case_word_equal word scratch first meter = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (result = .Err .Resource ∨ result = .Ok (decide (word.val.map Maps.siteTag = represented.map Maps.siteTag))) ∧
      after.work.spent.val ≤ meter.work.spent.val + word.val.length ∧
      (result = .Ok true → after.work.spent.val = meter.work.spent.val + word.val.length) :=
  StoredWord.case_equal ⟨length, bounded, cells⟩ word sameLength meter valid

private theorem mapped_key_eq (raw : SiteKey) (plan : Usize) (word : List SiteTag) :
    Maps.siteKey raw = ⟨plan.val, word.map Maps.siteTag⟩ ↔
      raw.plan = plan ∧ raw.word.val.map Maps.siteTag = word.map Maps.siteTag := by
  constructor
  · intro same
    exact ⟨UScalar.eq_of_val_eq (congrArg SharedSource.SiteKey.plan same),
      congrArg SharedSource.SiteKey.word same⟩
  · rintro ⟨samePlan, sameWord⟩
    change SharedSource.SiteKey.mk raw.plan.val (raw.word.val.map Maps.siteTag) =
      SharedSource.SiteKey.mk plan.val (word.map Maps.siteTag)
    rw [samePlan, sameWord]

private theorem StoredWord.select_cases {scratch : Scratch} {first last : Usize} {represented : List SiteTag}
    (stored : StoredWord scratch first last represented) (arms : alloc.vec.Vec SiteCase) (otherwise plan : Usize)
    (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after,
      dependent_occurrence_shared.select_case arms otherwise plan first last scratch meter = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (result = .Err .Resource ∨ ∃ next, result = .Ok next ∧ next.val =
        (((arms.val.map Maps.siteCase).find? fun arm =>
          decide (arm.key = ⟨plan.val, represented.map Maps.siteTag⟩)).map (·.next)).getD otherwise.val) ∧
      after.work.spent.val ≤ meter.work.spent.val + arms.val.length * (represented.length + 1) := by
  let key : SharedSource.SiteKey := ⟨plan.val, represented.map Maps.siteTag⟩
  let expected (index : Nat) : Nat :=
    ((((arms.val.drop index).map Maps.siteCase).find? fun arm => decide (arm.key = key)).map (·.next)).getD otherwise.val
  let unit : Nat := represented.length + 1
  let post (result : (core.result.Result Usize OccSharedError) × Meter) : Prop :=
    Cost.Valid result.2 ∧ result.2.remaining.val ≤ meter.remaining.val ∧
      result.2.work.spent.val + result.2.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (result.1 = .Err .Resource ∨ ∃ next, result.1 = .Ok next ∧ next.val = expected 0) ∧
      result.2.work.spent.val ≤ meter.work.spent.val + arms.val.length * unit
  let invariant (state : Meter × Usize) : Prop :=
    Cost.Valid state.1 ∧ state.1.remaining.val ≤ meter.remaining.val ∧
      state.1.work.spent.val + state.1.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      state.2.val ≤ arms.val.length ∧
      state.1.work.spent.val ≤ meter.work.spent.val + state.2.val * unit ∧ expected state.2.val = expected 0
  have unitPositive : 0 < unit := by simp [unit]
  have specification : dependent_occurrence_shared.select_case arms otherwise plan first last scratch meter ⦃ post ⦄ := by
    unfold dependent_occurrence_shared.select_case dependent_occurrence_shared.select_case_loop
    apply loop.spec_decr_nat (inv := invariant) (measure := fun (_, position) => arms.val.length - position.val)
    · rintro ⟨current, position⟩ ⟨currentValid, currentBound, currentCost, positionBound, currentWork, positionExpected⟩
      dsimp only at currentValid currentBound currentCost positionBound currentWork positionExpected
      dsimp only
      by_cases ended : position >= alloc.vec.Vec.len arms
      · have past : arms.val.length ≤ position.val := by simpa using ended
        have value : otherwise.val = expected 0 := by
          have empty : arms.val.drop position.val = [] := List.drop_eq_nil_of_le past
          calc
            otherwise.val = expected position.val := by
              dsimp only [expected]
              rw [empty]
              rfl
            _ = expected 0 := positionExpected
        have returned : dependent_occurrence_shared.select_case_loop.body arms otherwise plan first last scratch current position =
            ok (ControlFlow.done (.Ok otherwise, current)) := by
          simp [dependent_occurrence_shared.select_case_loop.body, ended]
        rw [returned]
        simp only [spec_ok]
        change post (.Ok otherwise, current)
        dsimp only [post]
        exact ⟨currentValid, currentBound, currentCost, Or.inr ⟨otherwise, rfl, value⟩,
          by
            have same : position.val = arms.val.length := by omega
            simpa only [same] using currentWork⟩
      · have inside : position.val < arms.val.length := by simpa using Nat.lt_of_not_ge ended
        have currentLimit : current.work.spent.val ≤ meter.work.spent.val + arms.val.length * unit :=
          currentWork.trans (Nat.add_le_add_left (Nat.mul_le_mul_right unit positionBound) _)
        by_cases empty : current.remaining = 0#usize
        · have returned : dependent_occurrence_shared.select_case_loop.body arms otherwise plan first last scratch current position =
              ok (ControlFlow.done (.Err .Resource, current)) := by
            simp [dependent_occurrence_shared.select_case_loop.body, ended,
              Cost.tick_resource current .RouteCase empty, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
          rw [returned]
          simp only [spec_ok]
          change post (.Err .Resource, current)
          dsimp only [post]
          exact ⟨currentValid, currentBound, currentCost, Or.inl rfl, currentLimit⟩
        · obtain ⟨middle, charged, middleValid, spent, remaining⟩ :=
            Cost.tick_success current .RouteCase currentValid (by scalar_tac)
          obtain ⟨entry, fetched, entryValue⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec arms position inside)
          subst entry
          let arm := arms.val[position.val]
          have dropped : arms.val.drop position.val = arm :: arms.val.drop (position.val + 1) :=
            List.drop_eq_getElem_cons inside
          obtain ⟨next, advanced, nextValue⟩ := spec_imp_exists
            (Usize.add_spec (x := position) (y := 1#usize) (by have := arms.property; scalar_tac))
          have nextVal : next.val = position.val + 1 := by simpa using nextValue
          have stepLimit (after : Meter) (work : after.work.spent.val ≤ current.work.spent.val + unit) :
              after.work.spent.val ≤ meter.work.spent.val + arms.val.length * unit := by
            have step : after.work.spent.val ≤ meter.work.spent.val + (position.val + 1) * unit := by
              rw [Nat.add_mul, Nat.one_mul]
              omega
            exact step.trans (Nat.add_le_add_left (Nat.mul_le_mul_right unit (by omega)) _)
          have continuation (after : Meter) (afterValid : Cost.Valid after)
              (bound : after.remaining.val ≤ current.remaining.val)
              (conserved : after.work.spent.val + after.remaining.val = current.work.spent.val + current.remaining.val)
              (work : after.work.spent.val ≤ current.work.spent.val + unit)
              (notMatch : Maps.siteKey arm.key ≠ key) :
              invariant (after, next) ∧ arms.val.length - next.val < arms.val.length - position.val := by
            have skipped : expected position.val = expected (position.val + 1) := by
              simp only [expected, dropped, List.map_cons]
              simp [Maps.siteCase, notMatch]
            dsimp only [invariant]
            refine ⟨⟨afterValid, Nat.le_trans bound currentBound, conserved.trans currentCost, by omega, ?_, ?_⟩,
              by omega⟩
            · rw [nextVal, Nat.add_mul, Nat.one_mul]
              omega
            · rw [nextVal, ← skipped]
              exact positionExpected
          have cheap : middle.work.spent.val ≤ current.work.spent.val + unit := by omega
          have middleBound : middle.remaining.val ≤ current.remaining.val := by omega
          have middleCost : middle.work.spent.val + middle.remaining.val =
              current.work.spent.val + current.remaining.val := by omega
          by_cases samePlan : arm.key.plan = plan
          · dsimp only [arm] at samePlan
            obtain ⟨difference, subtracted, differenceValue⟩ := spec_imp_exists
              (Usize.sub_spec (x := last) (y := first) (by have := stored.length; scalar_tac))
            have differenceVal : difference.val = represented.length := by
              have scalar : difference.val = last.val - first.val := by simpa using differenceValue.1
              have := stored.length
              omega
            by_cases sameLength : arm.key.word.val.length = represented.length
            · have matchedLength : alloc.vec.Vec.len arm.key.word = difference := by
                apply UScalar.eq_of_val_eq
                simpa only [alloc.vec.Vec.len_val, differenceVal] using sameLength
              dsimp only [arm, alloc.vec.Vec.len] at matchedLength
              obtain ⟨comparison, after, compared, afterValid, compareBound, compareCost, compareMeaning, compareWork, _⟩ :=
                stored.case_equal arm.key.word sameLength middle middleValid
              have work : after.work.spent.val ≤ current.work.spent.val + unit := by
                dsimp only [unit]
                omega
              have bound : after.remaining.val ≤ current.remaining.val := Nat.le_trans compareBound middleBound
              have conserved := compareCost.trans middleCost
              rcases compareMeaning with resource | found
              · have returned : dependent_occurrence_shared.select_case_loop.body arms otherwise plan first last scratch current position =
                    ok (ControlFlow.done (.Err .Resource, after)) := by
                  dsimp only [arm] at compared
                  simp [dependent_occurrence_shared.select_case_loop.body, ended, charged,
                    alloc.vec.Vec.index_slice_index, fetched, samePlan, subtracted, matchedLength, compared, resource,
                    core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                rw [returned]
                simp only [spec_ok]
                change post (.Err .Resource, after)
                dsimp only [post]
                exact ⟨afterValid, Nat.le_trans bound currentBound, conserved.trans currentCost, Or.inl rfl,
                  stepLimit after work⟩
              · by_cases sameWord : arm.key.word.val.map Maps.siteTag = represented.map Maps.siteTag
                · have selected : Maps.siteKey arm.key = key :=
                    (mapped_key_eq arm.key plan represented).mpr ⟨samePlan, sameWord⟩
                  have picked : expected position.val = arm.next.val := by
                    simp only [expected, dropped, List.map_cons]
                    simp [Maps.siteCase, selected]
                  have returned : dependent_occurrence_shared.select_case_loop.body arms otherwise plan first last scratch current position =
                      ok (ControlFlow.done (.Ok arm.next, after)) := by
                    dsimp only [arm] at compared found sameWord
                    simp [dependent_occurrence_shared.select_case_loop.body, ended, charged,
                      alloc.vec.Vec.index_slice_index, fetched, samePlan, subtracted, matchedLength,
                      compared, found, sameWord, core.result.Result.Insts.CoreOpsTry.branch]
                    rfl
                  rw [returned]
                  simp only [spec_ok]
                  change post (.Ok arm.next, after)
                  dsimp only [post]
                  exact ⟨afterValid, Nat.le_trans bound currentBound, conserved.trans currentCost,
                    Or.inr ⟨arm.next, rfl, picked.symm.trans positionExpected⟩, stepLimit after work⟩
                · have notMatch : Maps.siteKey arm.key ≠ key := by
                    intro selected
                    exact sameWord ((mapped_key_eq arm.key plan represented).mp selected).2
                  have returned : dependent_occurrence_shared.select_case_loop.body arms otherwise plan first last scratch current position =
                      ok (ControlFlow.cont (after, next)) := by
                    dsimp only [arm] at compared found sameWord
                    simp [dependent_occurrence_shared.select_case_loop.body, ended, charged,
                      alloc.vec.Vec.index_slice_index, fetched, samePlan, subtracted, matchedLength,
                      compared, found, sameWord, advanced, core.result.Result.Insts.CoreOpsTry.branch]
                  rw [returned]
                  simp only [spec_ok]
                  exact continuation after afterValid bound conserved work notMatch
            · have mismatchedLength : alloc.vec.Vec.len arm.key.word ≠ difference := by
                intro equal
                have same := congrArg UScalar.val equal
                exact sameLength (by simpa only [alloc.vec.Vec.len_val, differenceVal] using same)
              have notMatch : Maps.siteKey arm.key ≠ key := by
                intro selected
                have same := congrArg List.length ((mapped_key_eq arm.key plan represented).mp selected).2
                exact sameLength (by simpa using same)
              have returned : dependent_occurrence_shared.select_case_loop.body arms otherwise plan first last scratch current position =
                  ok (ControlFlow.cont (middle, next)) := by
                dsimp only [arm, alloc.vec.Vec.len] at mismatchedLength
                simp [dependent_occurrence_shared.select_case_loop.body, ended, charged,
                  alloc.vec.Vec.index_slice_index, fetched, samePlan, subtracted, mismatchedLength,
                  advanced, core.result.Result.Insts.CoreOpsTry.branch]
              rw [returned]
              simp only [spec_ok]
              exact continuation middle middleValid middleBound middleCost cheap notMatch
          · have notMatch : Maps.siteKey arm.key ≠ key := by
              intro selected
              exact samePlan ((mapped_key_eq arm.key plan represented).mp selected).1
            have returned : dependent_occurrence_shared.select_case_loop.body arms otherwise plan first last scratch current position =
                ok (ControlFlow.cont (middle, next)) := by
              dsimp only [arm] at samePlan
              simp [dependent_occurrence_shared.select_case_loop.body, ended, charged,
                alloc.vec.Vec.index_slice_index, fetched, samePlan, advanced,
                core.result.Result.Insts.CoreOpsTry.branch]
            rw [returned]
            simp only [spec_ok]
            exact continuation middle middleValid middleBound middleCost cheap notMatch
    · exact ⟨valid, Nat.le_refl _, rfl, by simp, by simp, rfl⟩
  obtain ⟨⟨result, after⟩, returned, checked⟩ := spec_imp_exists specification
  refine ⟨result, after, returned, ?_⟩
  simpa only [post, expected, List.drop_zero, key, unit] using checked

/-- Ordered route cases use the exact retained PlanId and full actual-menu word;
the first matching key wins, otherwise the stored fallback is returned. -/
theorem select_case_exact (arms : alloc.vec.Vec SiteCase) (otherwise plan : Usize)
    (scratch : Scratch) (first last : Usize) (represented : List SiteTag) (meter : Meter)
    (valid : Cost.Valid meter) (length : last.val = first.val + represented.length)
    (bounded : last.val ≤ scratch.tags.val.length)
    (cells : ∀ index : Fin represented.length,
      scratch.tags.val[first.val + index.val]? = some ⟨some (represented.get index)⟩) :
    ∃ result after,
      dependent_occurrence_shared.select_case arms otherwise plan first last scratch meter = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (result = .Err .Resource ∨ ∃ next, result = .Ok next ∧ next.val =
        (((arms.val.map Maps.siteCase).find? fun arm =>
          decide (arm.key = ⟨plan.val, represented.map Maps.siteTag⟩)).map (·.next)).getD otherwise.val) ∧
      after.work.spent.val ≤ meter.work.spent.val + arms.val.length * (represented.length + 1) :=
  StoredWord.select_cases ⟨length, bounded, cells⟩ arms otherwise plan meter valid

private theorem mapped_route_select (owner prior otherwise : Usize) (arms : alloc.vec.Vec SiteCase)
    (history : List SharedSource.SiteKey) (key : SharedSource.SiteKey) (located : history[prior.val]? = some key) :
    (Maps.route ⟨owner, .Select prior arms otherwise⟩).eval history =
      (((arms.val.map Maps.siteCase).find? fun arm => decide (arm.key = key)).map (·.next)).getD otherwise.val := by
  simp only [Maps.route, Maps.routeKind, SharedSource.Route.eval, located]
  cases chosen : (arms.val.map Maps.siteCase).find? (fun arm => decide (arm.key = key)) <;> rfl

theorem route_next_closed (owner next : Usize) (incoming : Closure) (first last : Usize)
    (scratch : Scratch) (meter : Meter) (history : List SharedSource.SiteKey) :
    dependent_occurrence_shared.route_next ⟨owner, .Closed next⟩ incoming first last scratch meter = ok (.Ok next, meter) ∧
      (Maps.route ⟨owner, .Closed next⟩).eval history = next.val := ⟨rfl, rfl⟩

theorem route_next_current (owner otherwise : Usize) (arms : alloc.vec.Vec SiteCase)
    (incoming : Closure) (scratch : Scratch) (first last : Usize) (word : List SiteTag)
    (history : List SharedSource.SiteKey) (meter : Meter) (valid : Cost.Valid meter)
    (historyLength : history.length = owner.val) (length : last.val = first.val + word.length)
    (bounded : last.val ≤ scratch.tags.val.length)
    (cells : ∀ index : Fin word.length, scratch.tags.val[first.val + index.val]? = some ⟨some (word.get index)⟩) :
    ∃ result after,
      dependent_occurrence_shared.route_next ⟨owner, .Select owner arms otherwise⟩ incoming first last scratch meter =
        ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (result = .Err .Resource ∨ ∃ next, result = .Ok next ∧ next.val =
        (Maps.route ⟨owner, .Select owner arms otherwise⟩).eval
          (history ++ [⟨incoming.plan.val, word.map Maps.siteTag⟩])) ∧
      after.work.spent.val ≤ meter.work.spent.val + arms.val.length * (word.length + 1) := by
  obtain ⟨result, after, selected, afterValid, remaining, conserved, meaning, work⟩ :=
    select_case_exact arms otherwise incoming.plan scratch first last word meter valid length bounded cells
  have located : (history ++ [⟨incoming.plan.val, word.map Maps.siteTag⟩])[owner.val]? =
      some ⟨incoming.plan.val, word.map Maps.siteTag⟩ := by
    rw [← historyLength]
    simp
  have evaluated := mapped_route_select owner owner otherwise arms _ _ located
  refine ⟨result, after, ?_, afterValid, remaining, conserved, ?_, work⟩
  · simpa [dependent_occurrence_shared.route_next] using selected
  · rcases meaning with refused | ⟨next, resultEq, nextValue⟩
    · exact Or.inl refused
    · exact Or.inr ⟨next, resultEq, nextValue.trans evaluated.symm⟩

/-- A prior-call route reads the stored frame's own PlanId and finite word.
The frame lookup and word cells are the concrete retained-history invariant. -/
theorem route_next_prior (owner prior otherwise : Usize) (arms : alloc.vec.Vec SiteCase)
    (incoming : Closure) (first last : Usize) (scratch : Scratch) (frame : Frame) (word : List SiteTag)
    (history : List SharedSource.SiteKey) (meter : Meter) (valid : Cost.Valid meter)
    (older : prior ≠ owner) (retained : dependent_occurrence_shared.frame_at scratch prior = ok (.Ok frame))
    (length : frame.site_end.val = frame.site_start.val + word.length)
    (bounded : frame.site_end.val ≤ scratch.tags.val.length)
    (cells : ∀ index : Fin word.length,
      scratch.tags.val[frame.site_start.val + index.val]? = some ⟨some (word.get index)⟩)
    (located : history[prior.val]? = some ⟨frame.incoming.plan.val, word.map Maps.siteTag⟩) :
    ∃ result after,
      dependent_occurrence_shared.route_next ⟨owner, .Select prior arms otherwise⟩ incoming first last scratch meter =
        ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (result = .Err .Resource ∨ ∃ next, result = .Ok next ∧ next.val =
        (Maps.route ⟨owner, .Select prior arms otherwise⟩).eval history) ∧
      after.work.spent.val ≤ meter.work.spent.val + 1 + arms.val.length * (word.length + 1) := by
  by_cases empty : meter.remaining = 0#usize
  · refine ⟨.Err .Resource, meter, ?_, valid, Nat.le_refl _, rfl, Or.inl rfl, by omega⟩
    simp [dependent_occurrence_shared.route_next, older, Cost.tick_resource meter .Table empty,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · obtain ⟨middle, charged, middleValid, spent, remaining⟩ := Cost.tick_success meter .Table valid (by scalar_tac)
    obtain ⟨result, after, selected, afterValid, afterBound, afterCost, meaning, work⟩ :=
      select_case_exact arms otherwise frame.incoming.plan scratch frame.site_start frame.site_end word middle
        middleValid length bounded cells
    have evaluated := mapped_route_select owner prior otherwise arms history _ located
    refine ⟨result, after, ?_, afterValid, by omega, by omega, ?_, by omega⟩
    · simp [dependent_occurrence_shared.route_next, older, charged, retained, selected,
        core.result.Result.Insts.CoreOpsTry.branch]
    · rcases meaning with refused | ⟨next, resultEq, nextValue⟩
      · exact Or.inl refused
      · exact Or.inr ⟨next, resultEq, nextValue.trans evaluated.symm⟩

private theorem StoredWord.with_prefix {before after : Scratch} {first past boundary : Usize}
    {word tape : List SiteTag} (stored : StoredWord before first past word)
    (beforeTape : StoredWord before 0#usize boundary tape) (afterTape : StoredWord after 0#usize boundary tape)
    (inside : past.val ≤ boundary.val) : StoredWord after first past word := by
  refine ⟨stored.length, Nat.le_trans inside afterTape.bounded, ?_⟩
  intro index
  have tapeLength : boundary.val = tape.length := by simpa using beforeTape.length
  have pointBound : first.val + index.val < tape.length := by
    have := stored.length
    have := index.isLt
    omega
  let point : Fin tape.length := ⟨first.val + index.val, pointBound⟩
  have previous := beforeTape.lookup point
  have current := afterTape.lookup point
  have coordinate : (0#usize).val + point.val = first.val + index.val := by simp [point]
  rw [coordinate] at previous current
  have slots : TagSlot.mk (some (tape.get point)) = TagSlot.mk (some (word.get index)) :=
    Option.some.inj (previous.symm.trans (stored.lookup index))
  have same := Option.some.inj (congrArg TagSlot.value slots)
  rw [same] at current
  exact current

/-- Retained frames are observed through their own incoming PlanIds and finite words. -/
structure StoredHistory (scratch : Scratch) (completed usedTags : Usize)
    (keys : List SharedSource.SiteKey) : Prop where
  count : keys.length = completed.val
  frames : completed.val ≤ scratch.frames.val.length
  tape : ∃ word, StoredWord scratch 0#usize usedTags word
  lookup : ∀ index : Usize, index.val < completed.val → ∃ frame word,
    dependent_occurrence_shared.frame_at scratch index = ok (.Ok frame) ∧
    keys[index.val]? = some ⟨frame.incoming.plan.val, word.map Maps.siteTag⟩ ∧
    frame.incoming.capture_end.val = index.val ∧ frame.next.capture_end.val = index.val + 1 ∧
    frame.site_end.val ≤ usedTags.val ∧ StoredWord scratch frame.site_start frame.site_end word

private theorem StoredHistory.empty (scratch : Scratch) : StoredHistory scratch 0#usize 0#usize [] := by
  refine ⟨rfl, by simp, ⟨[], StoredWord.empty scratch 0#usize (by simp)⟩, ?_⟩
  intro _ impossible
  simp at impossible

private theorem StoredHistory.preserve {before after : Scratch} {completed usedTags : Usize}
    {keys : List SharedSource.SiteKey} (history : StoredHistory before completed usedTags keys)
    (tape : List SiteTag) (beforeTape : StoredWord before 0#usize usedTags tape)
    (afterTape : StoredWord after 0#usize usedTags tape) (frames : after.frames = before.frames) :
    StoredHistory after completed usedTags keys := by
  refine ⟨history.count, by simpa [frames] using history.frames, ⟨tape, afterTape⟩, ?_⟩
  intro index bound
  obtain ⟨frame, word, retained, key, capture, nextCapture, inside, represented⟩ := history.lookup index bound
  refine ⟨frame, word, ?_, key, capture, nextCapture, inside, represented.with_prefix beforeTape afterTape inside⟩
  calc
    dependent_occurrence_shared.frame_at after index = dependent_occurrence_shared.frame_at before index := by
      rw [Evaluation.frame_at_exact, Evaluation.frame_at_exact, frames]
    _ = ok (.Ok frame) := retained

private theorem StoredHistory.with_tags {scratch : Scratch} {completed usedTags nextTags : Usize}
    {keys : List SharedSource.SiteKey} (history : StoredHistory scratch completed usedTags keys)
    (word : List SiteTag) (tape : StoredWord scratch 0#usize nextTags word) (tagBound : usedTags.val ≤ nextTags.val) :
    StoredHistory scratch completed nextTags keys := by
  refine ⟨history.count, history.frames, ⟨word, tape⟩, ?_⟩
  intro index bound
  obtain ⟨frame, localWord, retained, key, capture, nextCapture, inside, represented⟩ := history.lookup index bound
  exact ⟨frame, localWord, retained, key, capture, nextCapture, Nat.le_trans inside tagBound, represented⟩

private theorem StoredHistory.snoc {scratch after : Scratch} {completed next usedTags : Usize}
    {keys : List SharedSource.SiteKey} (history : StoredHistory scratch completed usedTags keys)
    (frame : Frame) (word : List SiteTag) (capacity : completed.val < scratch.frames.val.length)
    (advanced : next.val = completed.val + 1) (incoming : frame.incoming.capture_end.val = completed.val)
    (nextCapture : frame.next.capture_end.val = next.val) (inside : frame.site_end.val ≤ usedTags.val)
    (represented : StoredWord scratch frame.site_start frame.site_end word)
    (returned : dependent_occurrence_shared.store_frame scratch completed frame = ok (.Ok (), after)) :
    StoredHistory after next usedTags (keys ++ [⟨frame.incoming.plan.val, word.map Maps.siteTag⟩]) := by
  obtain ⟨written, actual, tags, fresh, earlier⟩ :=
    Evaluation.store_frame_overwrites_stale scratch completed frame capacity
  have same := Result.ok.inj (returned.symm.trans actual)
  have equal : after = written := congrArg Prod.snd same
  subst written
  let prior := scratch.frames.val[completed.val]
  have located : scratch.frames.val[completed.val]? = some prior := by simp [prior, capacity]
  have sameEffect := Result.ok.inj (returned.symm.trans (Evaluation.store_frame_exact scratch completed frame prior located))
  have effect : after = { scratch with frames := scratch.frames.set completed ⟨some frame⟩ } := congrArg Prod.snd sameEffect
  have frameLength : after.frames.val.length = scratch.frames.val.length := by rw [effect]; simp [alloc.vec.Vec.set]
  refine ⟨?_, by rw [frameLength]; omega, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton, history.count]
    exact advanced.symm
  · obtain ⟨tape, stored⟩ := history.tape
    exact ⟨tape, stored.same_tags after tags⟩
  · intro index bound
    by_cases old : index.val < completed.val
    · obtain ⟨oldFrame, oldWord, retained, key, capture, nextOld, oldInside, window⟩ := history.lookup index old
      have keyBound : index.val < keys.length := by rw [history.count]; exact old
      refine ⟨oldFrame, oldWord, (earlier index old).trans retained, ?_, capture, nextOld, oldInside,
        window.same_tags after tags⟩
      simpa [List.getElem?_append, keyBound] using key
    · have sameIndex : index = completed := UScalar.eq_of_val_eq (by omega)
      subst index
      have key : (keys ++ [⟨frame.incoming.plan.val, word.map Maps.siteTag⟩])[completed.val]? =
          some ⟨frame.incoming.plan.val, word.map Maps.siteTag⟩ := by
        rw [← history.count]
        simp
      exact ⟨frame, word, fresh, key, incoming, nextCapture.trans advanced, inside, represented.same_tags after tags⟩

private theorem StoredHistory.route_next {scratch : Scratch} {completed usedTags : Usize}
    {keys : List SharedSource.SiteKey} (history : StoredHistory scratch completed usedTags keys)
    (source : Source) (route : Route) (owner : route.owner_call.val = completed.val)
    (formed : (Maps.route route).Valid (Maps.source source)) (incoming : Closure) (first last : Usize)
    (word : List SiteTag) (window : StoredWord scratch first last word) (inside : last.val ≤ usedTags.val)
    (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after,
      dependent_occurrence_shared.route_next route incoming first last scratch meter = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (result = .Err .Resource ∨ ∃ next, result = .Ok next ∧ next.val =
          (Maps.route route).eval (keys ++ [⟨incoming.plan.val, word.map Maps.siteTag⟩]) ∧
        (Maps.source source).planAt (completed.val + 1) next.val) ∧
      after.work.spent.val ≤ meter.work.spent.val +
        (match route.kind with
         | .Closed _ => 0
         | .Select _ arms _ => 1 + arms.val.length * (usedTags.val + 1)) := by
  have target (next : Usize)
      (same : next.val = (Maps.route route).eval (keys ++ [⟨incoming.plan.val, word.map Maps.siteTag⟩])) :
      (Maps.source source).planAt (completed.val + 1) next.val := by
    have possible := (Maps.route route).eval_target formed (keys ++ [⟨incoming.plan.val, word.map Maps.siteTag⟩])
    change (Maps.source source).planAt (route.owner_call.val + 1) _ at possible
    rw [owner, ← same] at possible
    exact possible
  cases route with
  | mk ownerCall kind =>
    change ownerCall.val = completed.val at owner
    cases kind with
    | Closed next =>
        have observed := route_next_closed ownerCall next incoming first last scratch meter
          (keys ++ [⟨incoming.plan.val, word.map Maps.siteTag⟩])
        exact ⟨.Ok next, meter, observed.1, valid, Nat.le_refl _, rfl,
          Or.inr ⟨next, rfl, observed.2.symm, target next observed.2.symm⟩, by simp⟩
    | Select prior arms otherwise =>
        have priorBound : prior.val ≤ ownerCall.val := formed.2.1
        by_cases current : prior = ownerCall
        · subst prior
          obtain ⟨result, after, returned, afterValid, remaining, conserved, meaning, work⟩ :=
            route_next_current ownerCall otherwise arms incoming scratch first last word keys meter valid
              (history.count.trans owner.symm) window.length window.bounded window.lookup
          have wordBound : word.length ≤ usedTags.val := by have := window.length; omega
          have product : arms.val.length * (word.length + 1) ≤ arms.val.length * (usedTags.val + 1) :=
            Nat.mul_le_mul_left _ (by omega)
          refine ⟨result, after, returned, afterValid, remaining, conserved, ?_, ?_⟩
          · rcases meaning with refused | ⟨next, resultEq, nextValue⟩
            · exact Or.inl refused
            · exact Or.inr ⟨next, resultEq, nextValue, target next nextValue⟩
          · change after.work.spent.val ≤ meter.work.spent.val + (1 + arms.val.length * (usedTags.val + 1))
            omega
        · have before : prior.val < completed.val := by
            have different : prior.val ≠ ownerCall.val := by
              intro same
              exact current (UScalar.eq_of_val_eq same)
            omega
          obtain ⟨frame, oldWord, retained, key, _, _, earlierEnd, represented⟩ := history.lookup prior before
          have keyBound : prior.val < keys.length := by rw [history.count]; exact before
          have located : (keys ++ [⟨incoming.plan.val, word.map Maps.siteTag⟩])[prior.val]? =
              some ⟨frame.incoming.plan.val, oldWord.map Maps.siteTag⟩ := by
            simpa [List.getElem?_append, keyBound] using key
          obtain ⟨result, after, returned, afterValid, remaining, conserved, meaning, work⟩ :=
            route_next_prior ownerCall prior otherwise arms incoming first last scratch frame oldWord _ meter valid
              current retained represented.length represented.bounded represented.lookup located
          have wordBound : oldWord.length ≤ usedTags.val := by have := represented.length; omega
          have product : arms.val.length * (oldWord.length + 1) ≤ arms.val.length * (usedTags.val + 1) :=
            Nat.mul_le_mul_left _ (by omega)
          refine ⟨result, after, returned, afterValid, remaining, conserved, ?_, ?_⟩
          · rcases meaning with refused | ⟨next, resultEq, nextValue⟩
            · exact Or.inl refused
            · exact Or.inr ⟨next, resultEq, nextValue, target next nextValue⟩
          · change after.work.spent.val ≤ meter.work.spent.val + (1 + arms.val.length * (usedTags.val + 1))
            omega

private theorem original_assoc_shape {ctx : Context} (level : SharedSource.Level) (formed : level.Valid ctx)
    (first second third inner : Nat)
    (outer : level.nodes[level.base]? = some (.choice inner third))
    (inside : level.nodes[inner]? = some (.choice first second)) :
    level.actualShape .original =
      .choice (.choice (level.unfold (first + 1) first) (level.unfold (second + 1) second))
        (level.unfold (third + 1) third) := by
  have outerRanks := formed.nodes level.base _ outer
  change inner < level.base ∧ third < level.base at outerRanks
  have innerRanks := formed.nodes inner _ inside
  change first < inner ∧ second < inner at innerRanks
  have baseStable := unfold_child level formed level.nodes.length level.base formed.base
  have innerStable := unfold_child level formed level.base inner outerRanks.1
  rw [SharedSource.Level.actualShape, SharedSource.Level.shape, ← baseStable]
  simp only [SharedSource.Level.unfold, outer, SharedSource.Shape.present]
  rw [← innerStable]
  simp only [SharedSource.Level.unfold, inside]
  rw [← unfold_child level formed inner first innerRanks.1,
    ← unfold_child level formed inner second innerRanks.2,
    ← unfold_child level formed level.base third outerRanks.2]
  rfl

private theorem shape_assoc_parse {terms : List SharedSource.Term}
    (first second third : SharedSource.Shape terms.length)
    (site : Scheduled.Site (.choice (first.code terms) (.choice (second.code terms) (third.code terms)))) :
    (SharedSource.Shape.choice (.choice first second) third).parse
        (SharedSource.siteWord ((Scheduled.Code.choice (.choice (first.code terms) (second.code terms))
          (third.code terms)).reassociateSites.symm site)) =
      (SharedSource.Shape.choice first (.choice second third)).parse (SharedSource.siteWord site) := by
  cases site with
  | left inner => simp [Scheduled.Code.reassociateSites, SharedSource.siteWord, SharedSource.Shape.parse]
  | right inner => cases inner <;>
      simp [Scheduled.Code.reassociateSites, SharedSource.siteWord, SharedSource.Shape.parse]

private theorem reassociate_inverse_release (first second third : Scheduled.Code)
    (site : Scheduled.Site (.choice first (.choice second third))) :
    ((Scheduled.Code.choice (.choice first second) third).reassociateSites.symm site).release = site.release := by
  cases site with
  | left inner => rfl
  | right inner => cases inner <;> rfl

private theorem level_head_site {ctx : Context} (level : SharedSource.Level) (formed : level.Valid ctx)
    (menu : SharedSource.Menu.Valid level .headAssoc) (site : Scheduled.Site (level.actualCode .headAssoc)) :
    ∃ first second third : Scheduled.Code,
      level.actualCode .original = .choice (.choice first second) third ∧
      ∃ actual : Scheduled.Site (.choice first (.choice second third)),
        SharedSource.siteWord actual = SharedSource.siteWord site ∧
        ∃ canonical : Scheduled.Site (level.actualCode .original),
          SharedSource.siteWord canonical = SharedSource.siteWord
            ((Scheduled.Code.choice (.choice first second) third).reassociateSites.symm actual) ∧
          (level.actualShape .original).slot canonical = (level.actualShape .headAssoc).slot site ∧
          canonical.release = site.release := by
  obtain ⟨first, second, third, inner, outer, inside⟩ := menu
  let left := level.unfold (first + 1) first
  let middle := level.unfold (second + 1) second
  let right := level.unfold (third + 1) third
  have originalShape : level.actualShape .original = .choice (.choice left middle) right :=
    original_assoc_shape level formed first second third inner outer inside
  have headShape : level.actualShape .headAssoc = .choice left (.choice middle right) :=
    assoc_shape level formed first second third inner outer inside
  have originalCode : level.actualCode .original =
      .choice (.choice (left.code level.emissions) (middle.code level.emissions)) (right.code level.emissions) := by
    rw [SharedSource.Level.actualCode, originalShape, SharedSource.Shape.code, SharedSource.Shape.code]
  have headCode : level.actualCode .headAssoc =
      .choice (left.code level.emissions) (.choice (middle.code level.emissions) (right.code level.emissions)) := by
    rw [SharedSource.Level.actualCode, headShape, SharedSource.Shape.code, SharedSource.Shape.code]
  let actual := cast (congrArg Scheduled.Site headCode) site
  let inverse := (Scheduled.Code.choice (.choice (left.code level.emissions) (middle.code level.emissions))
    (right.code level.emissions)).reassociateSites.symm actual
  let canonical := cast (congrArg Scheduled.Site originalCode.symm) inverse
  have actualWord : SharedSource.siteWord actual = SharedSource.siteWord site :=
    SharedSource.siteWord_transport headCode site
  have canonicalWord : SharedSource.siteWord canonical = SharedSource.siteWord inverse :=
    SharedSource.siteWord_transport originalCode.symm inverse
  have parseEq : (level.actualShape .original).parse (SharedSource.siteWord canonical) =
      (level.actualShape .headAssoc).parse (SharedSource.siteWord site) := by
    rw [canonicalWord, originalShape, headShape, ← actualWord]
    exact shape_assoc_parse left middle right actual
  have selected := ((level.actualShape .original).parse_slot canonical).symm.trans
    (parseEq.trans ((level.actualShape .headAssoc).parse_slot site))
  refine ⟨left.code level.emissions, middle.code level.emissions, right.code level.emissions,
    originalCode, actual, actualWord, canonical, canonicalWord, Option.some.inj selected, ?_⟩
  exact (site_release_transport originalCode.symm inverse).trans
    ((reassociate_inverse_release _ _ _ actual).trans (site_release_transport headCode site))

/-- Concrete source/prefix observation, joining finite storage to the whole semantic snapshot. -/
structure CursorState (source : Source) (scratch : Scratch) (completed usedTags : Usize) (cursor : Cursor)
    {index : Nat} (closure : SharedSource.Closure (Maps.source source) index) : Prop where
  history : StoredHistory scratch completed usedTags closure.cursor.history
  packets : Evaluation.Prefix source scratch completed closure.snapshot
  incoming : cursor.incoming.plan.val = closure.cursor.plan
  capture : cursor.incoming.capture_end.val = completed.val
  head_plan : completed.val = 0 → cursor.incoming.plan = source.root_plan
  bounded : index ≤ (Maps.source source).levels.length

private theorem CursorState.count {source : Source} {scratch : Scratch} {completed usedTags : Usize} {cursor : Cursor}
    {index : Nat} {closure : SharedSource.Closure (Maps.source source) index}
    (state : CursorState source scratch completed usedTags cursor closure) : completed.val = index :=
  state.history.count.symm.trans closure.cursor.length

private theorem CursorState.initial (source : Source) (scratch : Scratch) (valid : (Maps.source source).Valid) :
    CursorState source scratch 0#usize 0#usize
      ⟨⟨source.root_plan, 0#usize⟩, 0#usize, 0#usize⟩
      (⟨SharedSource.Cursor.initial (Maps.source source) valid,
        (Maps.seed source.seed).snapshot valid.seed⟩ : SharedSource.Closure (Maps.source source) 0) :=
  ⟨StoredHistory.empty scratch, Evaluation.Prefix.initial source scratch valid.seed,
    rfl, rfl, by intro _; rfl, by omega⟩

private theorem CursorState.preserve {source : Source} {before after : Scratch} {completed usedTags : Usize}
    {cursor : Cursor} {index : Nat} {closure : SharedSource.Closure (Maps.source source) index}
    (state : CursorState source before completed usedTags cursor closure) (tape : List SiteTag)
    (beforeTape : StoredWord before 0#usize usedTags tape) (afterTape : StoredWord after 0#usize usedTags tape)
    (frames : after.frames = before.frames) : CursorState source after completed usedTags cursor closure :=
  ⟨state.history.preserve tape beforeTape afterTape frames, state.packets.same_frames after frames,
    state.incoming, state.capture, state.head_plan, state.bounded⟩

private theorem CursorState.plan_view {source : Source} {scratch : Scratch} {completed usedTags : Usize}
    {cursor : Cursor} {index : Nat} {closure : SharedSource.Closure (Maps.source source) index}
    (state : CursorState source scratch completed usedTags cursor closure) (valid : (Maps.source source).Valid)
    (live : index < (Maps.source source).levels.length) :
    ∃ plan menu routes level,
      source.plans.val[cursor.incoming.plan.val]? = some plan ∧
      plan.kind = .Call menu routes ∧ plan.level.val = index ∧
      Maps.plan plan = (Maps.source source).planRecord index closure.cursor.plan closure.cursor.position ∧
      Maps.menu menu = (closure.cursor.callData valid live).menu ∧
      routes.val.map (·.val) = (closure.cursor.callData valid live).routes ∧
      source.levels.val[plan.level.val]? = some level ∧
      Maps.level level = (Maps.source source).levelRecord index := by
  have mappedPlan : (source.plans.val[cursor.incoming.plan.val]?).map Maps.plan =
      some ((Maps.source source).planRecord index closure.cursor.plan closure.cursor.position) := by
    have retained := (Maps.source source).planRecord_lookup index closure.cursor.plan closure.cursor.position
    simpa [Maps.source, state.incoming] using retained
  obtain ⟨plan, planLookup, planMap⟩ := Option.map_eq_some_iff.mp mappedPlan
  have planLevel : plan.level.val = index :=
    (congrArg SharedSource.Plan.level planMap).trans
      ((Maps.source source).planRecord_level index closure.cursor.plan closure.cursor.position)
  have mappedKind : Maps.planKind plan.kind =
      .call (closure.cursor.callData valid live).menu (closure.cursor.callData valid live).routes := by
    exact (congrArg SharedSource.Plan.kind planMap).trans (closure.cursor.callData valid live).kind
  have mappedLevel : (source.levels.val[plan.level.val]?).map Maps.level =
      some ((Maps.source source).levelRecord index) := by
    have retained := (Maps.source source).levelRecord_lookup index live
    simpa [Maps.source, planLevel] using retained
  obtain ⟨level, levelLookup, levelMap⟩ := Option.map_eq_some_iff.mp mappedLevel
  cases kind : plan.kind with
  | Done => simp [kind, Maps.planKind] at mappedKind
  | Call menu routes =>
      have same : Maps.menu menu = (closure.cursor.callData valid live).menu ∧
          routes.val.map (·.val) = (closure.cursor.callData valid live).routes := by
        simpa [kind, Maps.planKind] using mappedKind
      exact ⟨plan, menu, routes, level, planLookup, kind, planLevel, planMap, same.1, same.2, levelLookup, levelMap⟩

private theorem CursorState.head_view {source : Source} {scratch : Scratch} {completed usedTags : Usize}
    {cursor : Cursor} {index : Nat} {closure : SharedSource.Closure (Maps.source source) index}
    (state : CursorState source scratch completed usedTags cursor closure) (valid : (Maps.source source).Valid)
    (live : index < (Maps.source source).levels.length) (zero : completed.val = 0)
    (plan : Plan) (menu : Menu) (routes : alloc.vec.Vec Usize) (level : Level)
    (planLookup : source.plans.val[cursor.incoming.plan.val]? = some plan)
    (kind : plan.kind = .Call menu routes) (planLevel : plan.level.val = index)
    (levelLookup : source.levels.val[plan.level.val]? = some level) :
    menu = .Original ∧ SharedSource.Menu.Valid (Maps.level level) .headAssoc := by
  have nonempty : (Maps.source source).levels ≠ [] := by
    intro empty
    simp [empty] at live
  obtain ⟨headPlan, headLevel, headRoutes, rootLookup, _, rootKind, headLookup, headFormed⟩ := valid.head nonempty
  have rawRoot : source.plans.val[source.root_plan.val]? = some plan := by
    simpa [state.head_plan zero] using planLookup
  have mappedRoot : (Maps.source source).plans[(Maps.source source).rootPlan]? = some (Maps.plan plan) := by
    simpa [Maps.source] using congrArg (Option.map Maps.plan) rawRoot
  have planEq : Maps.plan plan = headPlan := Option.some.inj (mappedRoot.symm.trans rootLookup)
  have menuEq : Maps.menu menu = .original := by
    have sameKind := congrArg SharedSource.Plan.kind planEq
    exact (show Maps.menu menu = .original ∧ routes.val.map (·.val) = headRoutes by
      simpa [Maps.plan, Maps.planKind, kind, rootKind] using sameKind).1
  have nativeMenu : menu = .Original := by
    cases menu <;> simp_all [Maps.menu]
  have indexZero : index = 0 := state.count.symm.trans zero
  have mappedLevel : (Maps.source source).levels[0]? = some (Maps.level level) := by
    simpa [Maps.source, planLevel, indexZero] using congrArg (Option.map Maps.level) levelLookup
  have levelEq : Maps.level level = headLevel := Option.some.inj (mappedLevel.symm.trans headLookup)
  exact ⟨nativeMenu, by simpa [levelEq] using headFormed⟩

private theorem CursorState.route_view {source : Source} {scratch : Scratch} {completed usedTags : Usize}
    {cursor : Cursor} {index : Nat} {closure : SharedSource.Closure (Maps.source source) index}
    (state : CursorState source scratch completed usedTags cursor closure) (valid : (Maps.source source).Valid)
    (live : index < (Maps.source source).levels.length) (routes : alloc.vec.Vec Usize)
    (routesMap : routes.val.map (·.val) = (closure.cursor.callData valid live).routes)
    (slot : Usize) (selected : Fin ((Maps.source source).levelRecord index).emissions.length)
    (slotEq : slot.val = selected.val) :
    ∃ routeId route, routes.val[slot.val]? = some routeId ∧
      source.routes.val[routeId.val]? = some route ∧
      Maps.route route = closure.cursor.route valid live selected ∧
      route.owner_call.val = completed.val ∧ (Maps.route route).Valid (Maps.source source) := by
  have routesLength : routes.val.length = ((Maps.source source).levelRecord index).emissions.length := by
    have sameLength := congrArg List.length routesMap
    simpa only [List.length_map, (closure.cursor.callData_routes valid live).1] using sameLength
  have inside : slot.val < routes.val.length := by rw [routesLength, slotEq]; exact selected.isLt
  let routeId := routes.val[slot.val]
  have routeIdLookup : routes.val[slot.val]? = some routeId := by simp [routeId, inside]
  have identifier : routeId.val = closure.cursor.routeId valid live selected := by
    have atSlot := congrArg (fun entries : List Nat => entries[slot.val]?) routesMap
    rw [List.getElem?_map, routeIdLookup] at atSlot
    have selectedLookup : (closure.cursor.callData valid live).routes[slot.val]? =
        some (closure.cursor.routeId valid live selected) := by
      rw [slotEq]
      simp [SharedSource.Cursor.routeId]
    exact Option.some.inj (atSlot.trans selectedLookup)
  have mappedLookup : (source.routes.val[routeId.val]?).map Maps.route =
      some (closure.cursor.route valid live selected) := by
    have retained := closure.cursor.route_lookup valid live selected
    simpa [Maps.source, identifier] using retained
  obtain ⟨route, lookup, mapped⟩ := Option.map_eq_some_iff.mp mappedLookup
  have owner : route.owner_call.val = completed.val := by
    have sameOwner := (congrArg SharedSource.Route.ownerCall mapped).trans
      (closure.cursor.route_owner valid live selected)
    exact sameOwner.trans state.count.symm
  have formed : (Maps.route route).Valid (Maps.source source) := by
    apply valid.routes
    change Maps.route route ∈ source.routes.val.map Maps.route
    exact List.mem_map.mpr ⟨route, List.mem_of_getElem? lookup, rfl⟩
  exact ⟨routeId, route, routeIdLookup, lookup, mapped, owner, formed⟩

/-- Exact consumed segment, with the existing inverse head reassociation when requested.
The segment ends at Emit; the enclosing selector checks the terminal Stop. -/
def ConsumedSite (level : SharedSource.Level) (menu : SharedSource.Menu) (normalize : Bool)
    (input : OccSharedPathInput) (start finish : Usize) (site : Scheduled.Site (level.actualCode menu)) : Prop :=
  ∃ word : List SiteTag,
    (∀ point : Fin word.length, inputAt input (start.val + point.val) = some (word.get point)) ∧
    finish.val = start.val + word.length ∧
    if normalize then
      ∃ first second third : Scheduled.Code,
        level.actualCode menu = .choice (.choice first second) third ∧
        ∃ observed : Scheduled.Site (.choice first (.choice second third)),
          word.map Maps.siteTag = SharedSource.siteWord observed ∧
          SharedSource.siteWord site = SharedSource.siteWord
            ((Scheduled.Code.choice (.choice first second) third).reassociateSites.symm observed)
    else word.map Maps.siteTag = SharedSource.siteWord site

private theorem ConsumedSite.transport (first second : SharedSource.Level) (same : first = second)
    (firstMenu secondMenu : SharedSource.Menu) (menus : firstMenu = secondMenu)
    (normalize : Bool) (input : OccSharedPathInput) (start finish : Usize)
    (site : Scheduled.Site (first.actualCode firstMenu)) (next : Scheduled.Site (second.actualCode secondMenu))
    (words : SharedSource.siteWord next = SharedSource.siteWord site)
    (consumed : ConsumedSite first firstMenu normalize input start finish site) :
    ConsumedSite second secondMenu normalize input start finish next := by
  rcases consumed with ⟨word, reads, endEq, meaning⟩
  refine ⟨word, reads, endEq, ?_⟩
  cases normalize with
  | false => simpa only [Bool.false_eq_true, ↓reduceIte, words] using meaning
  | true =>
      obtain ⟨left, middle, right, code, observed, observedWord, selected⟩ := meaning
      exact ⟨left, middle, right, by simpa [same, menus] using code, observed, observedWord,
        words.trans selected⟩

private theorem StoredWord.copy_selected_site {ctx : Context} {scratch : Scratch}
    {usedTags : Usize} {retained : List SiteTag} (stored : StoredWord scratch 0#usize usedTags retained)
    (level : Level) (menu : Menu) (normalize : Bool) (formed : (Maps.level level).Valid ctx)
    (head : normalize = true → menu = .Original ∧ SharedSource.Menu.Valid (Maps.level level) .headAssoc)
    (input : OccSharedPathInput) (start : Usize) (parsed : Parsed) (walkMeter copyMeter : Meter)
    (walkValid : Cost.Valid walkMeter) (copyValid : Cost.Valid copyMeter)
    (walked : dependent_occurrence_shared.walk_site level (if normalize then .HeadAssoc else menu)
      input start walkMeter = ok (.Ok parsed, copyMeter)) :
    ∃ site : Scheduled.Site ((Maps.level level).actualCode (Maps.menu menu)),
      ∃ word result after final,
        dependent_occurrence_shared.copy_word input start parsed.end normalize scratch usedTags copyMeter =
          ok (result, after, final) ∧
        Copied scratch 0#usize usedTags retained word copyMeter result after final ∧
        word.map Maps.siteTag = SharedSource.siteWord site ∧
        (((Maps.level level).actualShape (Maps.menu menu)).slot site).val = parsed.slot.val ∧
        parsed.release.val = site.release ∧ ConsumedSite (Maps.level level) (Maps.menu menu) normalize input start parsed.end site := by
  cases normalize with
  | false =>
      obtain ⟨word, reads, endEq, site, meaning, slot, release⟩ :=
        walk_site_released level menu input start walkMeter copyMeter parsed walkValid formed (by simpa using walked)
      obtain ⟨result, after, final, copied, finalValid, remaining, conserved, frames, capacity, prior, outcome⟩ :=
        stored.copy_loop input start parsed.end word reads endEq copyMeter copyValid
      refine ⟨site, word, result, after, final, ?_,
        ⟨finalValid, remaining, conserved, frames, capacity, prior, outcome⟩, meaning.symm, slot, release,
        ⟨word, reads, endEq, meaning.symm⟩⟩
      simpa [dependent_occurrence_shared.copy_word] using copied
  | true =>
      obtain ⟨rfl, menuFormed⟩ := head rfl
      obtain ⟨word, reads, endEq, site, meaning, slot, release⟩ :=
        walk_site_released level .HeadAssoc input start walkMeter copyMeter parsed walkValid formed
          (by simpa using walked)
      obtain ⟨first, second, third, originalCode, actual, actualWord, canonical, canonicalWord, sameSlot, sameRelease⟩ :=
        level_head_site (Maps.level level) formed menuFormed site
      obtain ⟨result, after, final, produced, copied, checked, producedWord⟩ :=
        stored.copy_head_site input start parsed.end word reads endEq copyMeter copyValid
          first second third actual (meaning.symm.trans actualWord.symm)
      exact ⟨canonical, produced, result, after, final, copied, checked,
        producedWord.trans canonicalWord.symm, (congrArg Fin.val sameSlot).trans slot,
        release.trans sameRelease.symm, word, reads, endEq, first, second, third, originalCode,
        actual, meaning.symm.trans actualWord.symm, canonicalWord⟩

private theorem StoredWord.take_right {scratch : Scratch} {first middle past : Usize}
    {prefixWord word : List SiteTag} (stored : StoredWord scratch first past (prefixWord ++ word))
    (split : middle.val = first.val + prefixWord.length) : StoredWord scratch middle past word := by
  refine ⟨by have := stored.length; simp only [List.length_append] at this; omega, stored.bounded, ?_⟩
  intro index
  let point : Fin (prefixWord ++ word).length := ⟨prefixWord.length + index.val, by simp⟩
  have selected := stored.lookup point
  have coordinate : first.val + point.val = middle.val + index.val := by dsimp only [point]; omega
  have item : (prefixWord ++ word).get point = word.get index := by
    simp [List.get_eq_getElem, point]
  simpa only [coordinate, item] using selected

private theorem CursorState.after_copy {source : Source} {scratch after : Scratch}
    {completed usedTags nextTags : Usize} {cursor : Cursor} {index : Nat}
    {closure : SharedSource.Closure (Maps.source source) index}
    (state : CursorState source scratch completed usedTags cursor closure)
    (retained produced : List SiteTag) (stored : StoredWord scratch 0#usize usedTags retained)
    (meter final : Meter) (copied : Copied scratch 0#usize usedTags retained produced meter (.Ok nextTags) after final) :
    CursorState source after completed nextTags cursor closure ∧
      StoredWord after usedTags nextTags produced ∧ usedTags.val ≤ nextTags.val := by
  rcases copied.outcome with refused | ⟨next, same, complete⟩
  · rcases refused with impossible | impossible <;> cases impossible
  · cases same
    have enlarged : usedTags.val ≤ nextTags.val := by
      have oldLength := stored.length
      have newLength := complete.length
      simp only [List.length_append] at newLength
      omega
    have preserved := state.preserve retained stored copied.prior copied.frames
    exact ⟨⟨preserved.history.with_tags _ complete enlarged, preserved.packets, preserved.incoming,
        preserved.capture, preserved.head_plan, preserved.bounded⟩,
      complete.take_right (by simpa using stored.length), enlarged⟩

private theorem level_term_view (level : Level) (semantic : SharedSource.Level) (mapped : Maps.level level = semantic)
    (slot : Usize) (selected : Fin semantic.emissions.length) (slotEq : slot.val = selected.val) :
    ∃ term, level.emissions.val[slot.val]? = some term ∧ Maps.term term = semantic.emissions.get selected := by
  have sameEmissions : level.emissions.val.map Maps.term = semantic.emissions := congrArg SharedSource.Level.emissions mapped
  have retained : (level.emissions.val[slot.val]?).map Maps.term = some (semantic.emissions.get selected) := by
    rw [← List.getElem?_map, sameEmissions, slotEq]
    simp [List.get_eq_getElem]
  exact Option.map_eq_some_iff.mp retained

private theorem CursorState.evaluate_selected {source : Source} {scratch : Scratch}
    {completed usedTags : Usize} {cursor : Cursor} {index : Nat}
    {closure : SharedSource.Closure (Maps.source source) index}
    (state : CursorState source scratch completed usedTags cursor closure) (valid : (Maps.source source).Valid)
    (live : index < (Maps.source source).levels.length)
    (site : Scheduled.Site (((Maps.source source).levelRecord index).actualCode
      (closure.cursor.callData valid live).menu))
    (term : Term) (termMap : Maps.term term = ((Maps.source source).levelRecord index).emissions.get
      ((((Maps.source source).levelRecord index).actualShape (closure.cursor.callData valid live).menu).slot site))
    (meter : Meter) (meterValid : Cost.Valid meter) :
    let level := (Maps.source source).levelRecord index
    let formed := valid.levels index level ((Maps.source source).levelRecord_lookup index live)
    ∃ result after, dependent_occurrence_shared.evaluate source scratch completed term meter = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (result = .Err .Resource ∨ ∃ raw, result = .Ok raw ∧ Maps.packet raw = some ⟨level.declaration.family,
        Scheduled.evalSite (level.actualFormed formed (closure.cursor.callData valid live).menu)
          closure.snapshot.env () site⟩) := by
  dsimp only
  let level := (Maps.source source).levelRecord index
  let formed := valid.levels index level ((Maps.source source).levelRecord_lookup index live)
  let shape := level.actualShape (closure.cursor.callData valid live).menu
  have typed : (Maps.term term).Valid ((Maps.source source).contextAt index) level.declaration := by
    rw [termMap]
    exact formed.emissions _ (List.get_mem _ _)
  obtain ⟨result, after, returned, afterValid, conserved, meaning⟩ :=
    state.packets.evaluate term level.declaration typed meter meterValid
  obtain ⟨_, accountedMeter, accounted, _, remaining, _, _⟩ :=
    Evaluation.evaluate_accounted source scratch completed term meter meterValid
  have sameMeter : after = accountedMeter := congrArg Prod.snd (Result.ok.inj (returned.symm.trans accounted))
  refine ⟨result, after, returned, afterValid, by simpa only [sameMeter] using remaining, conserved, ?_⟩
  rcases meaning with resource | ⟨raw, resultEq, decoded⟩
  · exact Or.inl resource
  · refine Or.inr ⟨raw, resultEq, ?_⟩
    rw [SharedSource.Level.actualFormed, shape.evalSite_slot formed.emissions closure.snapshot.env () site]
    let old : { chosen : SharedSource.Term // chosen.Valid ((Maps.source source).contextAt index) level.declaration } :=
      ⟨Maps.term term, typed⟩
    let fresh : { chosen : SharedSource.Term // chosen.Valid ((Maps.source source).contextAt index) level.declaration } :=
      ⟨level.emissions.get (shape.slot site), formed.emissions _ (List.get_mem _ _)⟩
    have same : old = fresh := Subtype.ext termMap
    have operation := congrArg (fun chosen : { chosen : SharedSource.Term //
        chosen.Valid ((Maps.source source).contextAt index) level.declaration } =>
      evalOperation (chosen.val.formed chosen.property) closure.snapshot.env ()) same
    exact decoded.trans (congrArg (fun packet : Packet level.declaration.family =>
      (some ⟨level.declaration.family, packet⟩ : Option ((family : Family) × Packet family))) operation)

private theorem prefix_context_cast {first second : Context} (same : first = second)
    (source : Source) (scratch : Scratch) (completed : Usize) (snapshot : LawfulPackets first)
    (represented : Evaluation.Prefix source scratch completed snapshot) :
    Evaluation.Prefix source scratch completed (cast (congrArg LawfulPackets same) snapshot) := by
  cases same
  exact represented

private theorem CursorState.publish {source : Source} {scratch : Scratch}
    {completed usedTags : Usize} {cursor : Cursor} {index : Nat}
    {closure : SharedSource.Closure (Maps.source source) index}
    (state : CursorState source scratch completed usedTags cursor closure) (valid : (Maps.source source).Valid)
    (live : index < (Maps.source source).levels.length)
    (site : Scheduled.Site (((Maps.source source).levelRecord index).actualCode
      (closure.cursor.callData valid live).menu))
    (word : List SiteTag) (first : Usize) (window : StoredWord scratch first usedTags word)
    (wordMeaning : word.map Maps.siteTag = SharedSource.siteWord site)
    (packet : shared_seed.Packet) (decoded : Maps.packet packet = some
      ⟨((Maps.source source).levelRecord index).declaration.family,
        Scheduled.evalSite (((Maps.source source).levelRecord index).actualFormed
          (valid.levels index _ ((Maps.source source).levelRecord_lookup index live))
          (closure.cursor.callData valid live).menu) closure.snapshot.env () site⟩)
    (slot nextPlan nextCount nextInput release : Usize)
    (planEq : nextPlan.val = (closure.cursor.advance valid live site).plan)
    (advanced : nextCount.val = completed.val + 1) (capacity : completed.val < scratch.frames.val.length) :
    let frame : Frame := ⟨cursor.incoming, first, usedTags, slot, packet, ⟨nextPlan, nextCount⟩, release⟩
    ∃ after, dependent_occurrence_shared.store_frame scratch completed frame = ok (.Ok (), after) ∧
      CursorState source after nextCount usedTags ⟨⟨nextPlan, nextCount⟩, nextInput, release⟩
        (closure.advance valid live site) := by
  dsimp only
  let level := (Maps.source source).levelRecord index
  let formed := valid.levels index level ((Maps.source source).levelRecord_lookup index live)
  let frame : Frame := ⟨cursor.incoming, first, usedTags, slot, packet, ⟨nextPlan, nextCount⟩, release⟩
  obtain ⟨after, stored, packets⟩ := store_at_site source scratch completed closure.snapshot state.packets
    level.emissions level.declaration formed.emissions
    (level.actualShape (closure.cursor.callData valid live).menu)
    (level.declaration.originFormed formed.declaration) site frame decoded capacity nextCount advanced
  have history := state.history.snoc frame word capacity advanced state.capture rfl (Nat.le_refl _) window stored
  have historyEq : (closure.advance valid live site).cursor.history =
      closure.cursor.history ++ [⟨cursor.incoming.plan.val, word.map Maps.siteTag⟩] := by
    simp only [SharedSource.Closure.advance, SharedSource.Cursor.advance_history, state.incoming, wordMeaning]
  refine ⟨after, stored, ?_⟩
  refine ⟨?_, ?_, planEq, rfl, ?_, by omega⟩
  · rw [historyEq]
    exact history
  · exact prefix_context_cast ((Maps.source source).contextAt_succ index level
      ((Maps.source source).levelRecord_lookup index live)).symm source after nextCount _ packets
  · intro impossible
    have := advanced
    omega

private theorem store_frame_capacities (scratch after : Scratch) (index : Usize) (frame : Frame)
    (capacity : index.val < scratch.frames.val.length)
    (returned : dependent_occurrence_shared.store_frame scratch index frame = ok (.Ok (), after)) :
    after.frames.val.length = scratch.frames.val.length ∧ after.tags = scratch.tags ∧
      dependent_occurrence_shared.frame_at after index = ok (.Ok frame) ∧
      ∀ point : Fin index.val, after.frames.val[point.val]? = scratch.frames.val[point.val]? := by
  let old := scratch.frames.val[index.val]
  have located : scratch.frames.val[index.val]? = some old := by simp [old, capacity]
  have same := Result.ok.inj (returned.symm.trans (Evaluation.store_frame_exact scratch index frame old located))
  have effect : after = { scratch with frames := scratch.frames.set index ⟨some frame⟩ } := congrArg Prod.snd same
  rw [effect]
  refine ⟨by simp [alloc.vec.Vec.set], rfl, by simp [Evaluation.frame_at_exact, alloc.vec.Vec.set, capacity], ?_⟩
  intro point
  have different : index.val ≠ point.val := by have := point.isLt; omega
  simp [alloc.vec.Vec.set, different]

private theorem normalization_view (completed : Usize) (layout : Layout) :
    ∃ normalize, dependent_occurrence_shared.normalize_at completed layout = ok normalize ∧
      (normalize = true → completed.val = 0) := by
  cases layout with
  | Source => exact ⟨false, by simp [dependent_occurrence_shared.normalize_at,
      dependent_occurrence_shared.is_reassociated], by simp⟩
  | ReassociatedHead =>
      by_cases zero : completed = 0#usize
      · exact ⟨true, by simp [dependent_occurrence_shared.normalize_at, zero,
          dependent_occurrence_shared.is_reassociated], by intro _; simp [zero]⟩
      · exact ⟨false, by simp [dependent_occurrence_shared.normalize_at, zero], by simp⟩

private theorem StoredWord.same_prefix {before after : Scratch} {usedTags : Usize} {word : List SiteTag}
    (old : StoredWord before 0#usize usedTags word) (fresh : StoredWord after 0#usize usedTags word) :
    ∀ point : Fin usedTags.val, after.tags.val[point.val]? = before.tags.val[point.val]? := by
  intro point
  have length : usedTags.val = word.length := by simpa using old.length
  let selected : Fin word.length := ⟨point.val, by rw [← length]; exact point.isLt⟩
  have first : before.tags.val[point.val]? = some ⟨some (word.get selected)⟩ := by simpa [selected] using old.lookup selected
  have second : after.tags.val[point.val]? = some ⟨some (word.get selected)⟩ := by simpa [selected] using fresh.lookup selected
  exact second.trans first.symm

/-- One-step storage, consumption and snapshot observations. Refusals retain every
old committed cell; successful frames retain the selected source occurrence. -/
def StepPost (source : Source) (before : Scratch) (completed usedTags : Usize) (cursor : Cursor)
    {index : Nat} (closure : SharedSource.Closure (Maps.source source) index)
    (valid : (Maps.source source).Valid) (live : index < (Maps.source source).levels.length)
    (layout : Layout) (address : Address) (meter : Meter)
    (output : (core.result.Result Cursor OccSharedError) × Scratch × Usize × Usize × Meter) : Prop :=
  let (result, after, nextCount, nextTags, final) := output
  Cost.Valid final ∧ final.remaining.val ≤ meter.remaining.val ∧
    final.work.spent.val + final.remaining.val = meter.work.spent.val + meter.remaining.val ∧
    after.frames.val.length = before.frames.val.length ∧ after.tags.val.length = before.tags.val.length ∧
    (∀ point : Fin usedTags.val, after.tags.val[point.val]? = before.tags.val[point.val]?) ∧
    (∀ point : Fin completed.val, after.frames.val[point.val]? = before.frames.val[point.val]?) ∧
    match result with
    | .Err _ => nextCount = completed ∧ nextTags = usedTags ∧
        CursorState source after completed usedTags cursor closure
    | .Ok nextCursor => ∃ site : Scheduled.Site (((Maps.source source).levelRecord index).actualCode
          (closure.cursor.callData valid live).menu), ∃ frame : Frame,
        nextCount.val = completed.val + 1 ∧
        CursorState source after nextCount nextTags nextCursor (closure.advance valid live site) ∧
        nextCursor.release.val = max cursor.release.val site.release ∧
        dependent_occurrence_shared.frame_at after completed = ok (.Ok frame) ∧
        frame.incoming = cursor.incoming ∧ frame.site_start = usedTags ∧ frame.site_end = nextTags ∧
        frame.emit_slot.val = ((((Maps.source source).levelRecord index).actualShape
          (closure.cursor.callData valid live).menu).slot site).val ∧
        Maps.packet frame.packet = some ⟨((Maps.source source).levelRecord index).declaration.family,
          Scheduled.evalSite (((Maps.source source).levelRecord index).actualFormed
            (valid.levels index _ ((Maps.source source).levelRecord_lookup index live))
            (closure.cursor.callData valid live).menu) closure.snapshot.env () site⟩ ∧
        frame.next = nextCursor.incoming ∧ frame.accumulated_release = nextCursor.release ∧
        ∃ normalize, dependent_occurrence_shared.normalize_at completed layout = ok normalize ∧
          ConsumedSite ((Maps.source source).levelRecord index) (closure.cursor.callData valid live).menu normalize
            (.Address address.tags) cursor.input_cursor nextCursor.input_cursor site

private theorem StepPost.refused {source : Source} {before after : Scratch} {completed usedTags : Usize}
    {cursor : Cursor} {index : Nat} {closure : SharedSource.Closure (Maps.source source) index}
    {layout : Layout} {address : Address}
    (state : CursorState source after completed usedTags cursor closure) (valid : (Maps.source source).Valid)
    (live : index < (Maps.source source).levels.length) (meter final : Meter)
    (meterValid : Cost.Valid final)
    (remaining : final.remaining.val ≤ meter.remaining.val)
    (conserved : final.work.spent.val + final.remaining.val = meter.work.spent.val + meter.remaining.val)
    (frameCapacity : after.frames.val.length = before.frames.val.length)
    (tagCapacity : after.tags.val.length = before.tags.val.length)
    (cells : ∀ point : Fin usedTags.val, after.tags.val[point.val]? = before.tags.val[point.val]?)
    (frames : ∀ point : Fin completed.val, after.frames.val[point.val]? = before.frames.val[point.val]?) (error : OccSharedError) :
    StepPost source before completed usedTags cursor closure valid live layout address meter
      (.Err error, after, completed, usedTags, final) :=
  ⟨meterValid, remaining, conserved, frameCapacity, tagCapacity, cells, frames, rfl, rfl, state⟩

private theorem level_site_transport (first second : SharedSource.Level) (same : first = second)
    (firstMenu secondMenu : SharedSource.Menu) (menus : firstMenu = secondMenu)
    (site : Scheduled.Site (first.actualCode firstMenu)) :
    ∃ next : Scheduled.Site (second.actualCode secondMenu),
      SharedSource.siteWord next = SharedSource.siteWord site ∧
      ((second.actualShape secondMenu).slot next).val = ((first.actualShape firstMenu).slot site).val ∧
      next.release = site.release := by
  cases same
  cases menus
  exact ⟨site, rfl, rfl, rfl⟩

/-- The actual generated step preserves a represented prefix or publishes its exact
selected occurrence. Scope, cut and terminal checks belong to `select_inner`. -/
theorem select_step_correspondence (source : Source) (layout : Layout) (address : Address)
    (scratch : Scratch) (completed usedTags : Usize) (cursor : Cursor)
    {index : Nat} (closure : SharedSource.Closure (Maps.source source) index)
    (state : CursorState source scratch completed usedTags cursor closure)
    (valid : (Maps.source source).Valid) (live : index < (Maps.source source).levels.length)
    (meter : Meter) (meterValid : Cost.Valid meter) :
    ∃ output, dependent_occurrence_shared.select_step source layout address scratch completed usedTags cursor meter =
        ok output ∧ StepPost source scratch completed usedTags cursor closure valid live layout address meter output := by
  obtain ⟨normalize, normalized, atHead⟩ := normalization_view completed layout
  obtain ⟨plan, menu, routes, level, planLookup, planKind, planLevel, planMap, menuMap, routesMap,
      levelLookup, levelMap⟩ := state.plan_view valid live
  have formed : (Maps.level level).Valid ((Maps.source source).contextAt index) := by
    rw [levelMap]
    exact valid.levels index _ ((Maps.source source).levelRecord_lookup index live)
  have head : normalize = true → menu = .Original ∧ SharedSource.Menu.Valid (Maps.level level) .headAssoc := by
    intro chosen
    exact state.head_view valid live (atHead chosen) plan menu routes level planLookup planKind planLevel levelLookup
  obtain ⟨retained, tape⟩ := state.history.tape
  have selectedMenu : dependent_occurrence_shared.selected_menu normalize menu =
      ok (if normalize then .HeadAssoc else menu) := by cases normalize <;> rfl
  have finish (output : (core.result.Result Cursor OccSharedError) × Scratch × Usize × Usize × Meter)
      (returned : dependent_occurrence_shared.select_step source layout address scratch completed usedTags cursor meter = ok output)
      (checked : StepPost source scratch completed usedTags cursor closure valid live layout address meter output) :
      ∃ output, dependent_occurrence_shared.select_step source layout address scratch completed usedTags cursor meter =
        ok output ∧ StepPost source scratch completed usedTags cursor closure valid live layout address meter output :=
    ⟨output, returned, checked⟩
  have outcome : ∃ output, dependent_occurrence_shared.select_step source layout address scratch completed usedTags cursor meter =
      ok output ∧ StepPost source scratch completed usedTags cursor closure valid live layout address meter output := by
    by_cases capacity : completed >= alloc.vec.Vec.len scratch.frames
    · apply finish (.Err .Capacity, scratch, completed, usedTags, meter) _
        (StepPost.refused state valid live meter meter meterValid (Nat.le_refl _) rfl rfl rfl (by intro _; rfl) (by intro _; rfl) .Capacity)
      simp [dependent_occurrence_shared.select_step, normalized, capacity]
    ·
      have frameRoom : completed.val < scratch.frames.val.length := by simpa using Nat.lt_of_not_ge capacity
      obtain ⟨tableResult, firstMeter, firstTick, firstValid, firstRemaining, firstCost, _⟩ := Cost.tick_accounted meter .Table meterValid
      cases tableResult with
      | Err error =>
          apply finish (.Err error, scratch, completed, usedTags, firstMeter) _
            (StepPost.refused state valid live meter firstMeter firstValid (by omega) firstCost rfl rfl (by intro _; rfl) (by intro _; rfl) error)
          simp [dependent_occurrence_shared.select_step, normalized, capacity, firstTick,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      | Ok chargedUnit =>
        cases chargedUnit
        obtain ⟨levelResult, secondMeter, secondTick, secondValid, secondRemaining, secondCost, _⟩ :=
          Cost.tick_accounted firstMeter .Table firstValid
        cases levelResult with
        | Err error =>
            apply finish (.Err error, scratch, completed, usedTags, secondMeter) _
              (StepPost.refused state valid live meter secondMeter secondValid (by omega) (secondCost.trans firstCost) rfl rfl (by intro _; rfl) (by intro _; rfl) error)
            simp [dependent_occurrence_shared.select_step, normalized, capacity, firstTick, secondTick,
              alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
              planLookup, planKind, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        | Ok chargedUnit =>
          cases chargedUnit
          obtain ⟨walkResult, walkedMeter, walked, walkedValid, walkRemaining, walkCost⟩ :=
            walk_site_total level (if normalize then .HeadAssoc else menu) (.Address address.tags)
              cursor.input_cursor secondMeter secondValid
          cases walkResult with
          | Err error =>
              apply finish (.Err error, scratch, completed, usedTags, walkedMeter) _
                (StepPost.refused state valid live meter walkedMeter walkedValid (by omega)
                  (walkCost.trans (secondCost.trans firstCost)) rfl rfl (by intro _; rfl) (by intro _; rfl) error)
              simp [dependent_occurrence_shared.select_step, normalized, capacity, firstTick, secondTick,
                alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                planLookup, planKind, levelLookup, selectedMenu, walked, core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
          | Ok parsed =>
            obtain ⟨observed, word, copyResult, copiedScratch, copiedMeter, copied, copyChecked, wordMap, slotEq, siteRelease, consumption⟩ :=
              tape.copy_selected_site level menu normalize formed head (.Address address.tags) cursor.input_cursor parsed
                secondMeter walkedMeter secondValid walkedValid walked
            obtain ⟨site, siteWord, siteSlot, releaseEq⟩ := level_site_transport (Maps.level level)
              ((Maps.source source).levelRecord index) levelMap (Maps.menu menu)
              (closure.cursor.callData valid live).menu menuMap observed
            have selected : parsed.slot.val =
                ((((Maps.source source).levelRecord index).actualShape (closure.cursor.callData valid live).menu).slot site).val :=
              (siteSlot.trans slotEq).symm
            have wordMeaning : word.map Maps.siteTag = SharedSource.siteWord site := wordMap.trans siteWord.symm
            have releaseMeaning : parsed.release.val = site.release := siteRelease.trans releaseEq.symm
            have selectedInput := consumption.transport (Maps.level level)
              ((Maps.source source).levelRecord index) levelMap (Maps.menu menu)
              (closure.cursor.callData valid live).menu menuMap normalize (.Address address.tags)
              cursor.input_cursor parsed.end observed site siteWord
            have retainedCells := tape.same_prefix copyChecked.prior
            have retainedFrames : ∀ point : Fin completed.val,
                copiedScratch.frames.val[point.val]? = scratch.frames.val[point.val]? := by
              intro point
              rw [copyChecked.frames]
            have copyRemaining := copyChecked.remaining
            have preserved := state.preserve retained tape copyChecked.prior copyChecked.frames
            have copiedFrames : copiedScratch.frames.val.length = scratch.frames.val.length := by rw [copyChecked.frames]
            have copyCost := copyChecked.conserved.trans (walkCost.trans (secondCost.trans firstCost))
            cases copyResult with
            | Err error =>
                apply finish (.Err error, copiedScratch, completed, usedTags, copiedMeter) _
                  (StepPost.refused preserved valid live meter copiedMeter copyChecked.valid (by omega) copyCost
                    copiedFrames copyChecked.capacity retainedCells retainedFrames error)
                simp [dependent_occurrence_shared.select_step, normalized, capacity, firstTick, secondTick,
                  alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                  planLookup, planKind, levelLookup, selectedMenu, walked, copied, core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
            | Ok nextTags =>
              obtain ⟨enlarged, window, tagBound⟩ := state.after_copy retained word tape walkedMeter copiedMeter copyChecked
              obtain ⟨term, termLookup, termMap⟩ := level_term_view level _ levelMap parsed.slot _ selected
              obtain ⟨termResult, termMeter, termTick, termValid, termRemaining, termCost, _⟩ :=
                Cost.tick_accounted copiedMeter .Table copyChecked.valid
              cases termResult with
              | Err error =>
                  apply finish (.Err error, copiedScratch, completed, usedTags, termMeter) _
                    (StepPost.refused preserved valid live meter termMeter termValid (by omega) (termCost.trans copyCost)
                      copiedFrames copyChecked.capacity retainedCells retainedFrames error)
                  simp [dependent_occurrence_shared.select_step, normalized, capacity, firstTick, secondTick,
                    alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                    planLookup, planKind, levelLookup, selectedMenu, walked, copied, termTick,
                    core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
              | Ok chargedUnit =>
                cases chargedUnit
                obtain ⟨packetResult, packetMeter, evaluated, packetValid, packetRemaining, packetCost, packetMeaning⟩ :=
                  enlarged.evaluate_selected valid live site term termMap termMeter termValid
                rcases packetMeaning with refused | ⟨packet, packetEq, decoded⟩
                · apply finish (.Err .Resource, copiedScratch, completed, usedTags, packetMeter) _
                    (StepPost.refused preserved valid live meter packetMeter packetValid (by omega)
                      (packetCost.trans (termCost.trans copyCost)) copiedFrames copyChecked.capacity retainedCells retainedFrames .Resource)
                  simp [dependent_occurrence_shared.select_step, normalized, capacity, firstTick, secondTick,
                    alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                    planLookup, planKind, levelLookup, selectedMenu, walked, copied, termTick, termLookup, evaluated, refused,
                    core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                ·
                  obtain ⟨routeId, route, routeIdLookup, routeLookup, routeMap, owner, routeFormed⟩ :=
                    enlarged.route_view valid live routes routesMap parsed.slot _ selected
                  obtain ⟨routeIdResult, routeIdMeter, routeIdTick, routeIdValid, routeIdRemaining, routeIdCost, _⟩ :=
                    Cost.tick_accounted packetMeter .Table packetValid
                  cases routeIdResult with
                  | Err error =>
                      apply finish (.Err error, copiedScratch, completed, usedTags, routeIdMeter) _
                        (StepPost.refused preserved valid live meter routeIdMeter routeIdValid (by omega)
                          (routeIdCost.trans (packetCost.trans (termCost.trans copyCost))) copiedFrames copyChecked.capacity retainedCells retainedFrames error)
                      simp [dependent_occurrence_shared.select_step, normalized, capacity, firstTick, secondTick,
                        alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                        planLookup, planKind, levelLookup, selectedMenu, walked, copied, termTick, termLookup, evaluated, packetEq,
                        routeIdTick, core.result.Result.Insts.CoreOpsTry.branch,
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                  | Ok chargedUnit =>
                    cases chargedUnit
                    obtain ⟨routeResult, routeMeter, routeTick, routeValid, routeRemaining, routeCost, _⟩ :=
                      Cost.tick_accounted routeIdMeter .Table routeIdValid
                    cases routeResult with
                    | Err error =>
                        apply finish (.Err error, copiedScratch, completed, usedTags, routeMeter) _
                          (StepPost.refused preserved valid live meter routeMeter routeValid (by omega)
                            (routeCost.trans (routeIdCost.trans (packetCost.trans (termCost.trans copyCost))))
                            copiedFrames copyChecked.capacity retainedCells retainedFrames error)
                        simp [dependent_occurrence_shared.select_step, normalized, capacity, firstTick, secondTick,
                          alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                          planLookup, planKind, levelLookup, selectedMenu, walked, copied, termTick, termLookup, evaluated, packetEq,
                          routeIdTick, routeIdLookup, routeTick, core.result.Result.Insts.CoreOpsTry.branch,
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                    | Ok chargedUnit =>
                      cases chargedUnit
                      obtain ⟨nextResult, nextMeter, routed, nextValid, nextRemaining, nextCost, nextMeaning, _⟩ :=
                        enlarged.history.route_next source route owner routeFormed cursor.incoming usedTags nextTags word
                          window (Nat.le_refl _) routeMeter routeValid
                      rcases nextMeaning with refused | ⟨nextPlan, nextEq, nextValue, _⟩
                      · apply finish (.Err .Resource, copiedScratch, completed, usedTags, nextMeter) _
                          (StepPost.refused preserved valid live meter nextMeter nextValid (by omega)
                            (nextCost.trans (routeCost.trans (routeIdCost.trans (packetCost.trans (termCost.trans copyCost)))))
                            copiedFrames copyChecked.capacity retainedCells retainedFrames .Resource)
                        simp [dependent_occurrence_shared.select_step, normalized, capacity, firstTick, secondTick,
                          alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                          planLookup, planKind, levelLookup, selectedMenu, walked, copied, termTick, termLookup, evaluated, packetEq,
                          routeIdTick, routeIdLookup, routeTick, routeLookup, routed, refused,
                          core.result.Result.Insts.CoreOpsTry.branch,
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                      ·
                        have nextPlanValue : nextPlan.val = (closure.cursor.advance valid live site).plan := by
                          rw [SharedSource.Cursor.advance_plan, nextValue, routeMap, state.incoming, wordMeaning]
                        have scalarRoom : completed.val < Usize.max := by have := scratch.frames.property; omega
                        obtain ⟨nextCount, advanced, nextCountValue⟩ := successor_success completed scalarRoom
                        obtain ⟨released, measured, releasedValue⟩ := max_release_total cursor.release parsed.release
                        obtain ⟨frameResult, frameMeter, frameTick, frameValid, frameRemaining, frameCost, _⟩ :=
                          Cost.tick_accounted nextMeter .Frame nextValid
                        cases frameResult with
                        | Err error =>
                            apply finish (.Err error, copiedScratch, completed, usedTags, frameMeter) _
                              (StepPost.refused preserved valid live meter frameMeter frameValid (by omega) (by omega)
                                copiedFrames copyChecked.capacity retainedCells retainedFrames error)
                            simp [dependent_occurrence_shared.select_step, normalized, capacity, firstTick, secondTick,
                              alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                              planLookup, planKind, levelLookup, selectedMenu, walked, copied, termTick, termLookup, evaluated, packetEq,
                              routeIdTick, routeIdLookup, routeTick, routeLookup, routed, nextEq, advanced, measured, frameTick,
                              core.result.Result.Insts.CoreOpsTry.branch,
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                        | Ok chargedUnit =>
                          cases chargedUnit
                          have copiedRoom : completed.val < copiedScratch.frames.val.length := by rw [copiedFrames]; exact frameRoom
                          obtain ⟨after, published, afterState⟩ := enlarged.publish valid live site word usedTags window wordMeaning
                            packet decoded parsed.slot nextPlan nextCount parsed.end released nextPlanValue nextCountValue copiedRoom
                          apply finish (.Ok ⟨⟨nextPlan, nextCount⟩, parsed.end, released⟩, after, nextCount, nextTags, frameMeter)
                          · simp [dependent_occurrence_shared.select_step, normalized, capacity, firstTick, secondTick,
                              alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                              planLookup, planKind, levelLookup, selectedMenu, walked, copied, termTick, termLookup, evaluated, packetEq,
                              routeIdTick, routeIdLookup, routeTick, routeLookup, routed, nextEq, advanced, measured, frameTick, published,
                              core.result.Result.Insts.CoreOpsTry.branch]
                          dsimp only [StepPost]
                          obtain ⟨afterFrames, afterTags, retainedFrame, oldFrames⟩ := store_frame_capacities copiedScratch after completed _ copiedRoom published
                          refine ⟨frameValid, by omega, by omega, afterFrames.trans copiedFrames,
                            by rw [afterTags]; exact copyChecked.capacity,
                            (by intro point; simpa [afterTags] using retainedCells point),
                            (by intro point; exact (oldFrames point).trans (retainedFrames point)), site, _, nextCountValue, afterState, ?_, retainedFrame, rfl, rfl, rfl, selected, decoded, rfl, rfl, normalize, normalized, selectedInput⟩
                          exact releasedValue.trans (congrArg (max cursor.release.val) releaseMeaning)
  exact outcome

private def FrameAtSite (source : Source) (valid : (Maps.source source).Valid) {index : Nat}
    (closure : SharedSource.Closure (Maps.source source) index) (live : index < (Maps.source source).levels.length)
    (site : Scheduled.Site (((Maps.source source).levelRecord index).actualCode
      (closure.cursor.callData valid live).menu)) (release : Nat) (frame : Frame) : Prop :=
  frame.incoming.plan.val = closure.cursor.plan ∧ frame.incoming.capture_end.val = index ∧
    frame.next.plan.val = (closure.cursor.advance valid live site).plan ∧ frame.next.capture_end.val = index + 1 ∧
    frame.accumulated_release.val = max release site.release ∧
    frame.emit_slot.val = ((((Maps.source source).levelRecord index).actualShape
      (closure.cursor.callData valid live).menu).slot site).val ∧
    Maps.packet frame.packet = some ⟨((Maps.source source).levelRecord index).declaration.family,
      Scheduled.evalSite (((Maps.source source).levelRecord index).actualFormed
        (valid.levels index _ ((Maps.source source).levelRecord_lookup index live))
        (closure.cursor.callData valid live).menu) closure.snapshot.env () site⟩

private inductive SelectedPath (source : Source) (layout : Layout) (address : Address)
    (valid : (Maps.source source).Valid) :
    {index : Nat} → SharedSource.Closure (Maps.source source) index → Usize → Nat → Scratch → Prop where
  | initial {scratch : Scratch} : SelectedPath source layout address valid
      (⟨SharedSource.Cursor.initial (Maps.source source) valid,
        (Maps.seed source.seed).snapshot valid.seed⟩ : SharedSource.Closure (Maps.source source) 0) 0#usize 0 scratch
  | step {index : Nat} {closure : SharedSource.Closure (Maps.source source) index} {start : Usize} {release : Nat}
      {before after : Scratch} (earlier : SelectedPath source layout address valid closure start release before)
      (completed : Usize) (position : completed.val = index) (live : index < (Maps.source source).levels.length)
      (site : Scheduled.Site (((Maps.source source).levelRecord index).actualCode
        (closure.cursor.callData valid live).menu)) (normalize : Bool)
      (normalized : dependent_occurrence_shared.normalize_at completed layout = ok normalize)
      (finish : Usize) (consumed : ConsumedSite ((Maps.source source).levelRecord index)
        (closure.cursor.callData valid live).menu normalize (.Address address.tags) start finish site)
      (frame : Frame) (retained : dependent_occurrence_shared.frame_at after completed = ok (.Ok frame))
      (observation : FrameAtSite source valid closure live site release frame)
      (prior : ∀ point : Fin index, after.frames.val[point.val]? = before.frames.val[point.val]?) :
      SelectedPath source layout address valid (closure.advance valid live site) finish (max release site.release) after
  | preserve {index : Nat} {closure : SharedSource.Closure (Maps.source source) index} {input : Usize} {release : Nat}
      {before after : Scratch} (earlier : SelectedPath source layout address valid closure input release before)
      (cells : ∀ point : Fin index, after.frames.val[point.val]? = before.frames.val[point.val]?) :
      SelectedPath source layout address valid closure input release after

private theorem StepPost.success_bounds {source : Source} {before after : Scratch} {completed usedTags nextCount nextTags : Usize}
    {cursor nextCursor : Cursor} {index : Nat} {closure : SharedSource.Closure (Maps.source source) index}
    {valid : (Maps.source source).Valid} {live : index < (Maps.source source).levels.length}
    {layout : Layout} {address : Address} {meter final : Meter}
    (checked : StepPost source before completed usedTags cursor closure valid live layout address meter
      (.Ok nextCursor, after, nextCount, nextTags, final)) :
    nextCount.val = completed.val + 1 ∧ usedTags.val ≤ nextTags.val := by
  obtain ⟨_, _, _, _, _, _, _, site, frame, advanced, represented, _, retained, _, start, finish, _⟩ := checked
  obtain ⟨stored, word, found, _, _, _, _, window⟩ := represented.history.lookup completed (by omega)
  have same : stored = frame := core.result.Result.Ok.inj (Result.ok.inj (found.symm.trans retained))
  subst stored
  have span := window.length
  rw [start, finish] at span
  exact ⟨advanced, by omega⟩

private structure LoopState (source : Source) (layout : Layout) (address : Address) (valid : (Maps.source source).Valid)
    (initial : Scratch) (initialFrames initialTags count : Usize) (meter : Meter)
    (scratch : Scratch) (usedFrames usedTags : Usize) (current : Meter) (cursor : Cursor) : Prop where
  meter_valid : Cost.Valid current
  remaining : current.remaining.val ≤ meter.remaining.val
  conserved : current.work.spent.val + current.remaining.val = meter.work.spent.val + meter.remaining.val
  frame_capacity : scratch.frames.val.length = initial.frames.val.length
  tag_capacity : scratch.tags.val.length = initial.tags.val.length
  frames : ∀ point : Fin initialFrames.val, scratch.frames.val[point.val]? = initial.frames.val[point.val]?
  tags : ∀ point : Fin initialTags.val, scratch.tags.val[point.val]? = initial.tags.val[point.val]?
  frame_start : initialFrames.val ≤ usedFrames.val
  tag_start : initialTags.val ≤ usedTags.val
  bounded : usedFrames.val ≤ count.val
  semantic : ∃ index : Nat, ∃ closure : SharedSource.Closure (Maps.source source) index,
    CursorState source scratch usedFrames usedTags cursor closure ∧
      SelectedPath source layout address valid closure cursor.input_cursor cursor.release.val scratch

private def LoopPost (source : Source) (layout : Layout) (address : Address) (valid : (Maps.source source).Valid)
    (initial : Scratch) (initialFrames initialTags count : Usize) (meter : Meter)
    (output : (core.result.Result Usize OccSharedError) × Scratch × Usize × Usize × Meter) : Prop :=
  let (result, scratch, frames, tags, current) := output
  ∃ cursor, LoopState source layout address valid initial initialFrames initialTags count meter
      scratch frames tags current cursor ∧
    match result with
    | .Err _ => True
    | .Ok finish => frames = count ∧ finish = cursor.input_cursor

private theorem ConsumedSite.bounds {level : SharedSource.Level} {menu : SharedSource.Menu} {normalize : Bool}
    {input : OccSharedPathInput} {start finish : Usize} {site : Scheduled.Site (level.actualCode menu)}
    (consumed : ConsumedSite level menu normalize input start finish site) :
    start.val < finish.val ∧ finish.val ≤ inputLength input := by
  obtain ⟨word, reads, endEq, meaning⟩ := consumed
  have nonempty : word ≠ [] := by
    intro empty
    cases normalize with
    | false =>
        have selected : word.map Maps.siteTag = SharedSource.siteWord site := meaning
        have impossible : SharedSource.siteWord site = [] := by rw [← selected, empty]; rfl
        exact SharedSource.siteWord_nonempty site impossible
    | true =>
        obtain ⟨_, _, _, _, observed, observedWord, _⟩ := meaning
        have impossible : SharedSource.siteWord observed = [] := by rw [← observedWord, empty]; rfl
        exact SharedSource.siteWord_nonempty observed impossible
  have positive : 0 < word.length := by
    cases word with
    | nil => exact False.elim (nonempty rfl)
    | cons _ _ => exact Nat.zero_lt_succ _
  let last : Fin word.length := ⟨word.length - 1, by omega⟩
  have inside := inputAt_bound input (start.val + last.val) (word.get last) (reads last)
  dsimp only [last] at inside
  exact ⟨by omega, by omega⟩

private theorem SelectedPath.input_bound {source : Source} {layout : Layout} {address : Address}
    {valid : (Maps.source source).Valid} {index : Nat} {closure : SharedSource.Closure (Maps.source source) index}
    {input : Usize} {release : Nat} {scratch : Scratch} (path : SelectedPath source layout address valid closure input release scratch) :
    index ≤ input.val ∧ input.val ≤ address.tags.val.length := by
  induction path with
  | initial => simp
  | step earlier completed position live site normalize normalized finish consumed frame retained observation prior ih =>
      have bounds := consumed.bounds
      change _ < finish.val ∧ finish.val ≤ address.tags.val.length at bounds
      exact ⟨by omega, bounds.2⟩
  | preserve earlier cells ih => exact ih

private theorem LoopState.refused {source : Source} {layout : Layout} {address : Address}
    {valid : (Maps.source source).Valid} {initial scratch after : Scratch}
    {initialFrames initialTags count usedFrames usedTags nextFrames nextTags : Usize} {meter current final : Meter}
    {cursor : Cursor} {index : Nat} {closure : SharedSource.Closure (Maps.source source) index}
    (before : LoopState source layout address valid initial initialFrames initialTags count meter
      scratch usedFrames usedTags current cursor)
    (path : SelectedPath source layout address valid closure cursor.input_cursor cursor.release.val scratch)
    (live : index < (Maps.source source).levels.length) (error : OccSharedError)
    (checked : StepPost source scratch usedFrames usedTags cursor closure valid live layout address current
      (.Err error, after, nextFrames, nextTags, final)) :
    LoopState source layout address valid initial initialFrames initialTags count meter
      after nextFrames nextTags final cursor := by
  obtain ⟨afterValid, remaining, conserved, frames, tags, tagCells, frameCells, countEq, tagsEq, represented⟩ := checked
  have afterPath : SelectedPath source layout address valid closure cursor.input_cursor cursor.release.val after := by
    apply path.preserve
    intro point
    exact frameCells ⟨point.val, by rw [represented.count]; exact point.isLt⟩
  refine ⟨afterValid, Nat.le_trans remaining before.remaining, conserved.trans before.conserved,
    frames.trans before.frame_capacity, tags.trans before.tag_capacity, ?_, ?_, ?_, ?_, ?_,
    index, closure, ?_, afterPath⟩
  · intro point
    let old : Fin usedFrames.val := ⟨point.val, Nat.lt_of_lt_of_le point.isLt before.frame_start⟩
    exact (frameCells old).trans (before.frames point)
  · intro point
    let old : Fin usedTags.val := ⟨point.val, Nat.lt_of_lt_of_le point.isLt before.tag_start⟩
    exact (tagCells old).trans (before.tags point)
  · simpa only [countEq] using before.frame_start
  · simpa only [tagsEq] using before.tag_start
  · simpa only [countEq] using before.bounded
  · simpa only [countEq, tagsEq] using represented

private theorem LoopState.stepped {source : Source} {layout : Layout} {address : Address}
    {valid : (Maps.source source).Valid} {initial scratch after : Scratch}
    {initialFrames initialTags count usedFrames usedTags nextFrames nextTags : Usize} {meter current final : Meter}
    {cursor nextCursor : Cursor} {index : Nat} {closure : SharedSource.Closure (Maps.source source) index}
    (before : LoopState source layout address valid initial initialFrames initialTags count meter
      scratch usedFrames usedTags current cursor)
    (represented : CursorState source scratch usedFrames usedTags cursor closure)
    (path : SelectedPath source layout address valid closure cursor.input_cursor cursor.release.val scratch)
    (live : index < (Maps.source source).levels.length) (running : usedFrames.val < count.val)
    (checked : StepPost source scratch usedFrames usedTags cursor closure valid live layout address current
      (.Ok nextCursor, after, nextFrames, nextTags, final)) :
    LoopState source layout address valid initial initialFrames initialTags count meter
      after nextFrames nextTags final nextCursor := by
  have bounds := checked.success_bounds
  obtain ⟨afterValid, remaining, conserved, frames, tags, tagCells, frameCells,
    site, frame, advanced, afterState, releaseEq, retained, incoming, _, _, slot, decoded, next, released,
    normalize, normalized, consumed⟩ := checked
  refine ⟨afterValid, Nat.le_trans remaining before.remaining, conserved.trans before.conserved,
    frames.trans before.frame_capacity, tags.trans before.tag_capacity, ?_, ?_,
    by have := before.frame_start; omega, Nat.le_trans before.tag_start bounds.2, by omega,
    index + 1, closure.advance valid live site, afterState, ?_⟩
  · intro point
    let old : Fin usedFrames.val := ⟨point.val, Nat.lt_of_lt_of_le point.isLt before.frame_start⟩
    exact (frameCells old).trans (before.frames point)
  · intro point
    let old : Fin usedTags.val := ⟨point.val, Nat.lt_of_lt_of_le point.isLt before.tag_start⟩
    exact (tagCells old).trans (before.tags point)
  · have observation : FrameAtSite source valid closure live site cursor.release.val frame :=
      ⟨(congrArg (fun entry : Closure => entry.plan.val) incoming).trans represented.incoming,
        (congrArg (fun entry : Closure => entry.capture_end.val) incoming).trans
          (represented.capture.trans represented.count),
        (congrArg (fun entry : Closure => entry.plan.val) next).trans afterState.incoming,
        (congrArg (fun entry : Closure => entry.capture_end.val) next).trans (afterState.capture.trans afterState.count),
        (congrArg UScalar.val released).trans releaseEq, slot, decoded⟩
    have followed := SelectedPath.step path usedFrames represented.count live site normalize normalized
      nextCursor.input_cursor consumed frame retained observation (by
        intro point
        exact frameCells ⟨point.val, by rw [represented.count]; exact point.isLt⟩)
    simpa only [releaseEq] using followed

private theorem select_steps_loop_refined (source : Source) (layout : Layout) (address : Address)
    (valid : (Maps.source source).Valid) (initial : Scratch) (initialFrames initialTags count : Usize) (meter : Meter)
    (scratch : Scratch) (usedFrames usedTags : Usize) (current : Meter) (cursor : Cursor)
    (initialized : LoopState source layout address valid initial initialFrames initialTags count meter
      scratch usedFrames usedTags current cursor)
    (countBound : count.val ≤ (Maps.source source).levels.length) :
    ∃ output, dependent_occurrence_shared.select_steps_loop layout address.scope address.cut address.tags
        scratch usedFrames usedTags current source.scope source.seed source.levels source.plans source.routes
        source.root_plan count cursor = ok output ∧
      LoopPost source layout address valid initial initialFrames initialTags count meter output := by
  let invariant (state : Scratch × Usize × Usize × Meter × Cursor) : Prop :=
    LoopState source layout address valid initial initialFrames initialTags count meter
      state.1 state.2.1 state.2.2.1 state.2.2.2.1 state.2.2.2.2
  let post := LoopPost source layout address valid initial initialFrames initialTags count meter
  have specification : dependent_occurrence_shared.select_steps_loop layout address.scope address.cut address.tags
      scratch usedFrames usedTags current source.scope source.seed source.levels source.plans source.routes source.root_plan
      count cursor ⦃ post ⦄ := by
    unfold dependent_occurrence_shared.select_steps_loop
    apply loop.spec_decr_nat (inv := invariant) (measure := fun (_, frames, _, _, _) => count.val - frames.val)
    · rintro ⟨buffer, frames, tags, charged, here⟩ checked
      dsimp only [invariant] at checked
      dsimp only
      by_cases ended : frames >= count
      · have same : frames = count := UScalar.eq_of_val_eq (by have := checked.bounded; scalar_tac)
        have returned : dependent_occurrence_shared.select_steps_loop.body layout address.scope address.cut address.tags
            source.scope source.seed source.levels source.plans source.routes source.root_plan count
            buffer frames tags charged here = ok (ControlFlow.done (.Ok here.input_cursor, buffer, frames, tags, charged)) := by
          simp [dependent_occurrence_shared.select_steps_loop.body, ended]
        rw [returned]
        simp only [spec_ok]
        exact ⟨here, checked, same, rfl⟩
      · have running : frames.val < count.val := by scalar_tac
        obtain ⟨index, closure, represented, path⟩ := checked.semantic
        have live : index < (Maps.source source).levels.length := by have := represented.count; omega
        obtain ⟨⟨result, after, nextFrames, nextTags, final⟩, stepped, meaning⟩ :=
          select_step_correspondence source layout address buffer frames tags here closure represented valid live charged checked.meter_valid
        cases result with
        | Err error =>
            have returned : dependent_occurrence_shared.select_steps_loop.body layout address.scope address.cut address.tags
                source.scope source.seed source.levels source.plans source.routes source.root_plan count
                buffer frames tags charged here = ok (ControlFlow.done (.Err error, after, nextFrames, nextTags, final)) := by
              simp [dependent_occurrence_shared.select_steps_loop.body, ended, stepped,
                core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
            rw [returned]
            simp only [spec_ok]
            exact ⟨here, checked.refused path live error meaning, trivial⟩
        | Ok nextCursor =>
            have returned : dependent_occurrence_shared.select_steps_loop.body layout address.scope address.cut address.tags
                source.scope source.seed source.levels source.plans source.routes source.root_plan count
                buffer frames tags charged here = ok (ControlFlow.cont (after, nextFrames, nextTags, final, nextCursor)) := by
              simp [dependent_occurrence_shared.select_steps_loop.body, ended, stepped, core.result.Result.Insts.CoreOpsTry.branch]
            rw [returned]
            simp only [spec_ok]
            refine ⟨checked.stepped represented path live running meaning, ?_⟩
            have advanced := meaning.success_bounds.1
            omega
    · exact initialized
  exact spec_imp_exists specification

private theorem select_steps_refined (source : CheckedSource) (layout : Layout) (address : Address)
    (scratch : Scratch) (meter : Meter) (valid : (Maps.source source.source).Valid) (meterValid : Cost.Valid meter) :
    let count := if address.cut < alloc.vec.Vec.len source.source.levels then address.cut else alloc.vec.Vec.len source.source.levels
    count.val = min address.cut.val (Maps.source source.source).levels.length ∧
      ∃ output, dependent_occurrence_shared.select_steps source layout address scratch 0#usize 0#usize meter = ok output ∧
        LoopPost source.source layout address valid scratch 0#usize 0#usize count meter output := by
  let count := if address.cut < alloc.vec.Vec.len source.source.levels then address.cut else alloc.vec.Vec.len source.source.levels
  let cursor : Cursor := ⟨⟨source.source.root_plan, 0#usize⟩, 0#usize, 0#usize⟩
  let semantic : SharedSource.Closure (Maps.source source.source) 0 :=
    ⟨SharedSource.Cursor.initial (Maps.source source.source) valid, (Maps.seed source.source.seed).snapshot valid.seed⟩
  have levelsLength : (Maps.source source.source).levels.length = source.source.levels.val.length := by simp [Maps.source]
  have countValue : count.val = min address.cut.val (Maps.source source.source).levels.length := by
    by_cases below : address.cut < alloc.vec.Vec.len source.source.levels
    · have bound : address.cut.val < source.source.levels.val.length := by simpa using below
      simp [count, below, levelsLength, Nat.min_eq_left (Nat.le_of_lt bound)]
    · have bound : source.source.levels.val.length ≤ address.cut.val := by scalar_tac
      simp [count, below, levelsLength, Nat.min_eq_right bound]
  have countBound : count.val ≤ (Maps.source source.source).levels.length := by
    rw [countValue]
    exact Nat.min_le_right _ _
  have initialized : LoopState source.source layout address valid scratch 0#usize 0#usize count meter
      scratch 0#usize 0#usize meter cursor := by
    refine ⟨meterValid, Nat.le_refl _, rfl, rfl, rfl, ?_, ?_, by simp, by simp, by simp,
      0, semantic, CursorState.initial source.source scratch valid, SelectedPath.initial⟩
    · intro point
      have := point.isLt
      simp at this
    · intro point
      have := point.isLt
      simp at this
  obtain ⟨output, returned, checked⟩ := select_steps_loop_refined source.source layout address valid scratch 0#usize 0#usize count
    meter scratch 0#usize 0#usize meter cursor initialized countBound
  refine ⟨countValue, output, ?_, checked⟩
  by_cases below : address.cut < alloc.vec.Vec.len source.source.levels
  · simpa [dependent_occurrence_shared.select_steps, below, count, cursor] using returned
  · simpa [dependent_occurrence_shared.select_steps, below, count, cursor] using returned

private theorem take_snoc_before {α : Type} (items : List α) (last : α) (depth : Nat) (bound : depth ≤ items.length) :
    (items ++ [last]).take depth = items.take depth := by
  rw [List.take_append]
  simp [Nat.sub_eq_zero_of_le bound]

private theorem frame_at_prefix_eq (before after : Scratch) (index : Usize) (count : Nat)
    (bound : index.val < count) (cells : ∀ point : Fin count, after.frames.val[point.val]? = before.frames.val[point.val]?) :
    dependent_occurrence_shared.frame_at after index = dependent_occurrence_shared.frame_at before index := by
  rw [Evaluation.frame_at_exact, Evaluation.frame_at_exact, cells ⟨index.val, bound⟩]

private theorem SelectedPath.frame_prefix {source : Source} {layout : Layout} {address : Address}
    {valid : (Maps.source source).Valid} {index : Nat} {closure : SharedSource.Closure (Maps.source source) index}
    {input : Usize} {release : Nat} {scratch : Scratch}
    (path : SelectedPath source layout address valid closure input release scratch) (prior : Usize) (bound : prior.val < index) :
    ∃ prefixIndex : Nat, ∃ prefixClosure : SharedSource.Closure (Maps.source source) prefixIndex,
      ∃ prefixInput prefixRelease prefixScratch, ∃ live : prefixIndex < (Maps.source source).levels.length,
      ∃ site : Scheduled.Site (((Maps.source source).levelRecord prefixIndex).actualCode
        (prefixClosure.cursor.callData valid live).menu), ∃ frame : Frame,
      prefixIndex = prior.val ∧ prefixClosure.cursor.history = closure.cursor.history.take prefixIndex ∧
      SelectedPath source layout address valid prefixClosure prefixInput prefixRelease prefixScratch ∧
      dependent_occurrence_shared.frame_at scratch prior = ok (.Ok frame) ∧
      FrameAtSite source valid prefixClosure live site prefixRelease frame := by
  induction path generalizing prior with
  | initial => simp at bound
  | @step stepIndex beforeClosure start oldRelease before after earlier completed position live selected normalize normalized
      finish consumed frame retained observation cells ih =>
      by_cases older : prior.val < stepIndex
      · obtain ⟨prefixIndex, prefixClosure, prefixInput, prefixRelease, prefixScratch, prefixLive,
          site, oldFrame, coordinate, history, prefixPath, found, meaning⟩ := ih prior older
        have enough : prefixIndex ≤ beforeClosure.cursor.history.length := by
          have := beforeClosure.cursor.length
          omega
        refine ⟨prefixIndex, prefixClosure, prefixInput, prefixRelease, prefixScratch, prefixLive,
          site, oldFrame, coordinate, ?_, prefixPath,
          (frame_at_prefix_eq before after prior stepIndex older cells).trans found, meaning⟩
        change prefixClosure.cursor.history =
          (beforeClosure.cursor.history ++ [SharedSource.SiteKey.mk beforeClosure.cursor.plan (SharedSource.siteWord selected)]).take prefixIndex
        rw [take_snoc_before _ _ prefixIndex enough]
        exact history
      · have coordinate : stepIndex = prior.val := by omega
        have native : prior = completed := UScalar.eq_of_val_eq (by omega)
        refine ⟨stepIndex, beforeClosure, start, oldRelease, before, live, selected, frame,
          coordinate, ?_, earlier, by simpa only [native] using retained, observation⟩
        change beforeClosure.cursor.history =
          (beforeClosure.cursor.history ++ [SharedSource.SiteKey.mk beforeClosure.cursor.plan (SharedSource.siteWord selected)]).take stepIndex
        rw [take_snoc_before _ _ stepIndex (by rw [beforeClosure.cursor.length])]
        have whole : beforeClosure.cursor.history.take beforeClosure.cursor.history.length = beforeClosure.cursor.history := List.take_length
        simpa only [beforeClosure.cursor.length] using whole.symm
  | @preserve sameIndex sameClosure sameInput sameRelease before after earlier cells ih =>
      obtain ⟨prefixIndex, prefixClosure, prefixInput, prefixRelease, prefixScratch, live,
        site, frame, coordinate, history, prefixPath, found, meaning⟩ := ih prior bound
      exact ⟨prefixIndex, prefixClosure, prefixInput, prefixRelease, prefixScratch, live, site, frame,
        coordinate, history, prefixPath, (frame_at_prefix_eq before after prior sameIndex bound cells).trans found, meaning⟩

private theorem LoopState.charged {source : Source} {layout : Layout} {address : Address}
    {valid : (Maps.source source).Valid} {initial : Scratch} {initialFrames initialTags count : Usize}
    {meter current after : Meter} {scratch : Scratch} {usedFrames usedTags : Usize} {cursor : Cursor}
    (checked : LoopState source layout address valid initial initialFrames initialTags count meter
      scratch usedFrames usedTags current cursor)
    (afterValid : Cost.Valid after) (remaining : after.remaining.val ≤ current.remaining.val)
    (conserved : after.work.spent.val + after.remaining.val = current.work.spent.val + current.remaining.val) :
    LoopState source layout address valid initial initialFrames initialTags count meter
      scratch usedFrames usedTags after cursor :=
  ⟨afterValid, Nat.le_trans remaining checked.remaining, conserved.trans checked.conserved,
    checked.frame_capacity, checked.tag_capacity, checked.frames, checked.tags, checked.frame_start,
    checked.tag_start, checked.bounded, checked.semantic⟩

private def InnerPost (source : CheckedSource) (layout : Layout) (address : Address)
    (valid : (Maps.source source.source).Valid) (initial : Scratch) (meter : Meter)
    (output : (core.result.Result Unit OccSharedError) × Scratch × Usize × Usize × Meter) : Prop :=
  let count := if address.cut < alloc.vec.Vec.len source.source.levels then address.cut else alloc.vec.Vec.len source.source.levels
  let (result, scratch, frames, tags, current) := output
  ∃ cursor, LoopState source.source layout address valid initial 0#usize 0#usize count meter
      scratch frames tags current cursor ∧
    match result with
    | .Err _ => True
    | .Ok _ => frames = count ∧ address.scope = source.source.scope ∧
        address.tags.val[cursor.input_cursor.val]? = some Tag.Stop ∧
        cursor.input_cursor.val + 1 = address.tags.val.length

private theorem select_inner_refined (source : CheckedSource) (layout : Layout) (address : Address)
    (scratch : Scratch) (meter : Meter) (valid : (Maps.source source.source).Valid) (meterValid : Cost.Valid meter) :
    ∃ output, dependent_occurrence_shared.select_inner source layout address scratch 0#usize 0#usize meter = ok output ∧
      InnerPost source layout address valid scratch meter output := by
  let count := if address.cut < alloc.vec.Vec.len source.source.levels then address.cut else alloc.vec.Vec.len source.source.levels
  let initialCursor : Cursor := ⟨⟨source.source.root_plan, 0#usize⟩, 0#usize, 0#usize⟩
  let semantic : SharedSource.Closure (Maps.source source.source) 0 :=
    ⟨SharedSource.Cursor.initial (Maps.source source.source) valid, (Maps.seed source.source.seed).snapshot valid.seed⟩
  have initial : LoopState source.source layout address valid scratch 0#usize 0#usize count meter
      scratch 0#usize 0#usize meter initialCursor := by
    refine ⟨meterValid, Nat.le_refl _, rfl, rfl, rfl, ?_, ?_, by simp, by simp, by simp,
      0, semantic, CursorState.initial source.source scratch valid, SelectedPath.initial⟩
    · intro point
      have := point.isLt
      simp at this
    · intro point
      have := point.isLt
      simp at this
  have finish (result : core.result.Result Unit OccSharedError) (buffer : Scratch)
      (frames tags : Usize) (current : Meter) (cursor : Cursor)
      (checked : LoopState source.source layout address valid scratch 0#usize 0#usize count meter
        buffer frames tags current cursor)
      (meaning : match result with
        | .Err _ => True
        | .Ok _ => frames = count ∧ address.scope = source.source.scope ∧
            address.tags.val[cursor.input_cursor.val]? = some Tag.Stop ∧
            cursor.input_cursor.val + 1 = address.tags.val.length)
      (returned : dependent_occurrence_shared.select_inner source layout address scratch 0#usize 0#usize meter =
        ok (result, buffer, frames, tags, current)) :
      ∃ output, dependent_occurrence_shared.select_inner source layout address scratch 0#usize 0#usize meter = ok output ∧
        InnerPost source layout address valid scratch meter output := by
    cases result with
    | Err error => exact ⟨(.Err error, buffer, frames, tags, current), returned, cursor, checked, trivial⟩
    | Ok accepted => exact ⟨(.Ok accepted, buffer, frames, tags, current), returned, cursor, checked, meaning⟩
  by_cases scope : address.scope = source.source.scope
  · cases room : Usize.checked_add (alloc.vec.Vec.len address.tags) 1#usize with
    | none =>
        apply finish (.Err .Overflow) scratch 0#usize 0#usize meter initialCursor initial trivial
        simp [dependent_occurrence_shared.select_inner, scope, lift, room]
    | some reserved =>
        obtain ⟨_, ⟨result, buffer, frames, tags, current⟩, selected, cursor, checked, ended⟩ :=
          select_steps_refined source layout address scratch meter valid meterValid
        change LoopState source.source layout address valid scratch 0#usize 0#usize count meter
          buffer frames tags current cursor at checked
        cases result with
        | Err error =>
            apply finish (.Err error) buffer frames tags current cursor checked trivial
            simp [dependent_occurrence_shared.select_inner, scope, lift, room, selected,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        | Ok inputCursor =>
            obtain ⟨complete, consumed⟩ := ended
            obtain ⟨chargeResult, after, charged, afterValid, remaining, conserved, _⟩ :=
              Cost.tick_accounted current .Input checked.meter_valid
            have accounted := checked.charged afterValid remaining conserved
            cases chargeResult with
            | Err error =>
                apply finish (.Err error) buffer frames tags after cursor accounted trivial
                simp [dependent_occurrence_shared.select_inner, scope, lift, room, selected, charged,
                  core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
            | Ok acceptedUnit =>
                cases acceptedUnit
                by_cases outside : ¬ inputCursor.val < address.tags.val.length
                · apply finish (.Err .Path) buffer frames tags after cursor accounted trivial
                  simp [dependent_occurrence_shared.select_inner, scope, lift, room, selected, charged, outside,
                    core.result.Result.Insts.CoreOpsTry.branch]
                · have inside : inputCursor.val < address.tags.val.length := by omega
                  obtain ⟨tag, fetched, tagValue⟩ := spec_imp_exists
                    (alloc.vec.Vec.index_usize_spec address.tags inputCursor inside)
                  have atInput : address.tags.val[inputCursor.val]? = some tag := by
                    rw [tagValue]
                    simp [inside]
                  cases tag with
                  | Site siteTag =>
                      apply finish (.Err .Path) buffer frames tags after cursor accounted trivial
                      simp [dependent_occurrence_shared.select_inner, scope, lift, room, selected, charged,
                        fetched, dependent_occurrence_shared.is_stop, core.result.Result.Insts.CoreOpsTry.branch]
                  | Stop =>
                      obtain ⟨nextResult, advanced⟩ := successor_total inputCursor
                      cases nextResult with
                      | Err error =>
                          apply finish (.Err error) buffer frames tags after cursor accounted trivial
                          simp [dependent_occurrence_shared.select_inner, scope, lift, room, selected, charged, inside,
                            fetched, dependent_occurrence_shared.is_stop, advanced, core.result.Result.Insts.CoreOpsTry.branch,
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                      | Ok next =>
                          by_cases exactEnd : next.val = address.tags.val.length
                          · have finished : cursor.input_cursor.val + 1 = address.tags.val.length := by
                              have increment := successor_value inputCursor next advanced
                              rw [consumed] at increment
                              omega
                            apply finish (.Ok ()) buffer frames tags after cursor accounted
                              ⟨complete, scope, by simpa only [consumed] using atInput, finished⟩
                            simp [dependent_occurrence_shared.select_inner, scope, lift, room, selected, charged, inside,
                              fetched, dependent_occurrence_shared.is_stop, advanced, exactEnd,
                              core.result.Result.Insts.CoreOpsTry.branch]
                          · apply finish (.Err .Path) buffer frames tags after cursor accounted trivial
                            simp [dependent_occurrence_shared.select_inner, scope, lift, room, selected, charged,
                              fetched, dependent_occurrence_shared.is_stop, advanced, exactEnd,
                              core.result.Result.Insts.CoreOpsTry.branch]
  · apply finish (.Err .Scope) scratch 0#usize 0#usize meter initialCursor initial trivial
    simp [dependent_occurrence_shared.select_inner, scope]

private def SelectionPost (source : CheckedSource) (layout : Layout) (address : Address)
    (valid : (Maps.source source.source).Valid) (scratch : Scratch) (remaining : Usize)
    (result : core.result.Result Run Refusal) : Prop :=
  ∃ work, dependent_occurrence_shared.empty_work = ok work ∧
    match result with
    | .Err refusal => InnerPost source layout address valid scratch ⟨work, remaining⟩
        (.Err refusal.error, refusal.scratch, refusal.committed_frames, refusal.committed_tags,
          ⟨refusal.work, refusal.remaining⟩)
    | .Ok run => run.source = source ∧ run.requested_cut = address.cut ∧
        InnerPost source layout address valid scratch ⟨work, remaining⟩
          (.Ok (), run.scratch, run.used_frames, run.used_tags, ⟨run.work, run.remaining⟩)

private theorem select_refined (source : CheckedSource) (layout : Layout) (address : Address)
    (scratch : Scratch) (remaining : Usize) (valid : (Maps.source source.source).Valid) :
    ∃ result, dependent_occurrence_shared.select source layout address scratch remaining = ok result ∧
      SelectionPost source layout address valid scratch remaining result := by
  let work : Work := ⟨0#usize, 0#usize, 0#usize, 0#usize, 0#usize, 0#usize,
    0#usize, 0#usize, 0#usize, 0#usize, 0#usize⟩
  have initialized : dependent_occurrence_shared.empty_work = ok work := rfl
  have meterValid := Cost.initial_valid work remaining initialized
  obtain ⟨⟨result, buffer, frames, tags, current⟩, returned, checked⟩ :=
    select_inner_refined source layout address scratch ⟨work, remaining⟩ valid meterValid
  cases result with
  | Err error =>
      let refusal : Refusal := ⟨error, buffer, frames, tags, current.work, current.remaining⟩
      refine ⟨.Err refusal, ?_, work, initialized, ?_⟩
      · simp [dependent_occurrence_shared.select, initialized, returned, refusal]
      · exact checked
  | Ok acceptedUnit =>
      cases acceptedUnit
      let run : Run := ⟨source, address.cut, buffer, frames, tags, current.work, current.remaining⟩
      refine ⟨.Ok run, ?_, work, initialized, rfl, rfl, ?_⟩
      · simp [dependent_occurrence_shared.select, initialized, returned, run]
      · exact checked

private noncomputable def denoteFrom_contextToken (source : SharedSource.Source) (valid : source.Valid)
    (fuel index : Nat) (bound : index + fuel = source.levels.length) (ctx : Context)
    (same : ctx = source.contextAt index) (cursor : SharedSource.Cursor source index)
    (snapshot : LawfulPackets ctx) (depth : Nat) :
    ((source.denoteFrom valid fuel index bound ctx same cursor snapshot).take depth).Token ≃
      ((source.denoteFrom valid fuel index bound (source.contextAt index) rfl cursor
        (cast (congrArg LawfulPackets same) snapshot)).take depth).Token := by
  cases same
  exact Equiv.refl _

private theorem denoteFrom_contextToken_symm_observes (source : SharedSource.Source) (valid : source.Valid)
    (fuel index : Nat) (bound : index + fuel = source.levels.length) (ctx : Context)
    (same : ctx = source.contextAt index) (cursor : SharedSource.Cursor source index)
    (snapshot : LawfulPackets ctx) (depth : Nat)
    (token : ((source.denoteFrom valid fuel index bound (source.contextAt index) rfl cursor
      (cast (congrArg LawfulPackets same) snapshot)).take depth).Token) :
    let before := (source.denoteFrom valid fuel index bound ctx same cursor snapshot).take depth
    let after := (source.denoteFrom valid fuel index bound (source.contextAt index) rfl cursor
      (cast (congrArg LawfulPackets same) snapshot)).take depth
    let moved := (denoteFrom_contextToken source valid fuel index bound ctx same cursor snapshot depth).symm token
    SharedSource.tokenWord before moved = SharedSource.tokenWord after token ∧
      before.release moved = after.release token ∧ HEq (before.final moved) (after.final token) := by
  cases same
  exact ⟨rfl, rfl, HEq.rfl⟩

private theorem denoteFrom_step (source : SharedSource.Source) (valid : source.Valid)
    (fuel index : Nat) (bound : index + 1 + fuel = source.levels.length)
    (closure : SharedSource.Closure source index) (live : index < source.levels.length)
    (site : Scheduled.Site ((source.levelRecord index).actualCode (closure.cursor.callData valid live).menu))
    (depth : Nat) (token : ((source.denoteFrom valid fuel (index + 1) bound (source.contextAt (index + 1)) rfl
      (closure.advance valid live site).cursor (closure.advance valid live site).snapshot).take depth).Token) :
    let before := source.denoteFrom valid (fuel + 1) index (by omega) (source.contextAt index) rfl
      closure.cursor closure.snapshot
    let after := source.denoteFrom valid fuel (index + 1) bound (source.contextAt (index + 1)) rfl
      (closure.advance valid live site).cursor (closure.advance valid live site).snapshot
    ∃ earlier : (before.take (depth + 1)).Token,
      SharedSource.tokenWord (before.take (depth + 1)) earlier =
        SharedSource.siteWord site ++ SharedSource.tokenWord (after.take depth) token ∧
      (before.take (depth + 1)).release earlier = max site.release ((after.take depth).release token) ∧
      HEq ((before.take (depth + 1)).final earlier) ((after.take depth).final token) := by
  let level := source.levelRecord index
  let formed := valid.levels index level (source.levelRecord_lookup index live)
  let snapshot := Nested.extendAt (level.declaration.originFormed formed.declaration)
    (level.actualFormed formed (closure.cursor.callData valid live).menu) closure.snapshot site
  let same : (source.contextAt index ++ [level.declaration.field]) = source.contextAt (index + 1) :=
    (source.contextAt_succ index level (source.levelRecord_lookup index live)).symm
  let convert := denoteFrom_contextToken source valid fuel (index + 1) bound
    (source.contextAt index ++ [level.declaration.field]) same
    (closure.cursor.advance valid live site) snapshot depth
  let typed : ((source.denoteFrom valid fuel (index + 1) bound
      (source.contextAt (index + 1)) rfl (closure.cursor.advance valid live site)
      (cast (congrArg LawfulPackets same) snapshot)).take depth).Token := token
  let lifted := convert.symm typed
  have observations := denoteFrom_contextToken_symm_observes source valid fuel (index + 1)
    bound (source.contextAt index ++ [level.declaration.field]) same
    (closure.cursor.advance valid live site) snapshot depth typed
  dsimp only [level, formed, snapshot, same, convert, lifted, typed, SharedSource.Closure.advance] at observations ⊢
  refine ⟨⟨site, lifted⟩, ?_, ?_, ?_⟩
  · change SharedSource.siteWord site ++ _ = SharedSource.siteWord site ++ _
    exact congrArg (List.append (SharedSource.siteWord site)) observations.1
  · change max site.release _ = max site.release _
    exact congrArg (max site.release) observations.2.1
  · exact observations.2.2

private theorem SelectedPath.embed_tail {source : Source} {layout : Layout} {address : Address}
    {valid : (Maps.source source).Valid} {index : Nat} {closure : SharedSource.Closure (Maps.source source) index}
    {input : Usize} {release : Nat} {scratch : Scratch}
    (path : SelectedPath source layout address valid closure input release scratch) :
    ∀ (fuel : Nat) (bound : index + fuel = (Maps.source source).levels.length) (depth : Nat)
      (token : (((Maps.source source).denoteFrom valid fuel index bound
        ((Maps.source source).contextAt index) rfl closure.cursor closure.snapshot).take depth).Token),
      ∃ rootToken : (((Maps.source source).denote valid).take (index + depth)).Token,
        SharedSource.tokenWord (((Maps.source source).denote valid).take (index + depth)) rootToken =
          closure.cursor.history.flatMap (·.word) ++
            SharedSource.tokenWord (((Maps.source source).denoteFrom valid fuel index bound
              ((Maps.source source).contextAt index) rfl closure.cursor closure.snapshot).take depth) token ∧
        (((Maps.source source).denote valid).take (index + depth)).release rootToken =
          max release ((((Maps.source source).denoteFrom valid fuel index bound
            ((Maps.source source).contextAt index) rfl closure.cursor closure.snapshot).take depth).release token) ∧
        HEq ((((Maps.source source).denote valid).take (index + depth)).final rootToken)
          ((((Maps.source source).denoteFrom valid fuel index bound
            ((Maps.source source).contextAt index) rfl closure.cursor closure.snapshot).take depth).final token) := by
  induction path with
  | initial =>
      intro fuel bound depth token
      have same : fuel = (Maps.source source).levels.length := by omega
      subst fuel
      rw [Nat.zero_add]
      dsimp only [SharedSource.Source.denote, SharedSource.Source.formed, SharedSource.Source.contextAt,
        SharedSource.initialContext, List.take, List.map, List.append, Maps.source] at token ⊢
      refine ⟨token, rfl, ?_, HEq.rfl⟩
      simp only [Nat.zero_max]
      rfl
  | @step stepIndex beforeClosure start oldRelease before after earlier completed position live site normalize normalized
      finish consumed frame retained observation cells ih =>
      intro fuel bound depth token
      obtain ⟨earlierToken, words, released, final⟩ :=
        denoteFrom_step (Maps.source source) valid fuel stepIndex bound beforeClosure live site depth token
      obtain ⟨rootToken, rootWord, rootRelease, rootFinal⟩ :=
        ih (fuel + 1) (by omega) (depth + 1) earlierToken
      have aligned : (stepIndex + 1) + depth = stepIndex + (depth + 1) := by omega
      rw [aligned]
      refine ⟨rootToken, ?_, ?_, rootFinal.trans final⟩
      · rw [rootWord, words]
        simp only [SharedSource.Closure.advance, SharedSource.Cursor.advance_history,
          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      · rw [rootRelease, released]
        exact (Nat.max_assoc _ _ _).symm
  | preserve earlier cells ih => exact ih

private def emptyCutToken {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Nested.Supplied formed snapshot) : (supplied.take 0).Token := by
  cases supplied <;> exact ()

private theorem emptyCutToken_observes {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Nested.Supplied formed snapshot) :
    SharedSource.tokenWord (supplied.take 0) (emptyCutToken supplied) = [] ∧
      (supplied.take 0).release (emptyCutToken supplied) = 0 ∧
      HEq ((supplied.take 0).final (emptyCutToken supplied)) snapshot := by
  cases supplied <;> exact ⟨rfl, rfl, HEq.rfl⟩

private theorem SelectedPath.level_bound {source : Source} {layout : Layout} {address : Address}
    {valid : (Maps.source source).Valid} {index : Nat} {closure : SharedSource.Closure (Maps.source source) index}
    {input : Usize} {release : Nat} {scratch : Scratch}
    (path : SelectedPath source layout address valid closure input release scratch) :
    index ≤ (Maps.source source).levels.length := by
  induction path with
  | initial => exact Nat.zero_le _
  | step earlier completed position live site normalize normalized finish consumed frame retained observation cells ih =>
      exact Nat.succ_le_of_lt live
  | preserve earlier cells ih => exact ih

private theorem SelectedPath.cut_token {source : Source} {layout : Layout} {address : Address}
    {valid : (Maps.source source).Valid} {index : Nat} {closure : SharedSource.Closure (Maps.source source) index}
    {input : Usize} {release : Nat} {scratch : Scratch}
    (path : SelectedPath source layout address valid closure input release scratch) :
    ∃ token : (((Maps.source source).denote valid).take index).Token,
      SharedSource.tokenWord (((Maps.source source).denote valid).take index) token =
        closure.cursor.history.flatMap (·.word) ∧
      (((Maps.source source).denote valid).take index).release token = release ∧
      HEq ((((Maps.source source).denote valid).take index).final token) closure.snapshot := by
  have bounded := path.level_bound
  let supplied := (Maps.source source).denoteFrom valid ((Maps.source source).levels.length - index) index
    (by omega) ((Maps.source source).contextAt index) rfl closure.cursor closure.snapshot
  let tailToken := emptyCutToken supplied
  have embedded := path.embed_tail ((Maps.source source).levels.length - index) (by omega) 0 tailToken
  rw [Nat.add_zero] at embedded
  obtain ⟨token, words, released, final⟩ := embedded
  have observations := emptyCutToken_observes supplied
  refine ⟨token, ?_, ?_, final.trans observations.2.2⟩
  · rw [observations.1] at words
    simpa only [List.append_nil] using words
  · rw [observations.2.1, Nat.max_zero] at released
    exact released

theorem assoc_raw_shape (level : Level)
    (formed : SharedSource.Menu.Valid (Maps.level level) .headAssoc) :
    ∃ first second third inner,
      level.nodes.val[level.base.val]? = some (.Choice inner third) ∧
      level.nodes.val[inner.val]? = some (.Choice first second) := by
  obtain ⟨first, second, third, inner, outer, inside⟩ := formed
  obtain ⟨outerNode, retained, mapped⟩ : ∃ node,
      level.nodes.val[level.base.val]? = some node ∧ Maps.node node = .choice inner third := by
    simpa [Maps.level] using outer
  cases outerNode with
  | Empty | Emit _ _ | Gate _ _ | Captured _ => simp [Maps.node] at mapped
  | Choice rawInner rawThird =>
      have same : rawInner.val = inner ∧ rawThird.val = third := by simpa [Maps.node] using mapped
      rw [← same.1] at inside
      obtain ⟨innerNode, innerRetained, innerMapped⟩ : ∃ node,
          level.nodes.val[rawInner.val]? = some node ∧ Maps.node node = .choice first second := by
        simpa [Maps.level] using inside
      cases innerNode with
      | Empty | Emit _ _ | Gate _ _ | Captured _ => simp [Maps.node] at innerMapped
      | Choice rawFirst rawSecond => exact ⟨rawFirst, rawSecond, rawThird, rawInner, retained, innerRetained⟩

theorem swap_raw_shape (level : Level)
    (formed : SharedSource.Menu.Valid (Maps.level level) .swapCapturedPair) :
    ∃ entries, level.nodes.val[level.base.val]? = some (.Captured entries) ∧ entries.val.length = 2 := by
  obtain ⟨first, second, stored⟩ := formed
  obtain ⟨node, retained, mapped⟩ : ∃ node,
      level.nodes.val[level.base.val]? = some node ∧ Maps.node node = .captured [first, second] := by
    simpa [Maps.level] using stored
  cases node with
  | Empty | Emit _ _ | Choice _ _ | Gate _ _ => simp [Maps.node] at mapped
  | Captured entries =>
      refine ⟨entries, retained, ?_⟩
      have count := congrArg (fun node : SharedSource.Node => match node with
        | .captured entries => entries.length
        | _ => 0) mapped
      simpa [Maps.node] using count



private theorem tick_ready (meter : Meter) (charge : Charge) (valid : Cost.Valid meter) :
    ∃ result after, dependent_occurrence_shared.tick meter charge = ok (result, after) ∧ Cost.Valid after ∧
      after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (result = .Ok () ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  by_cases empty : meter.remaining = 0#usize
  · exact ⟨.Err .Resource, meter, Cost.tick_resource meter charge empty, valid, Nat.le_refl _, rfl,
      Or.inr ⟨rfl, by simp [empty]⟩⟩
  · obtain ⟨after, charged, afterValid, spent, remaining⟩ := Cost.tick_success meter charge valid (by scalar_tac)
    exact ⟨.Ok (), after, charged, afterValid, by omega, by omega, Or.inl rfl⟩

private theorem read_input_present (input : OccSharedPathInput) (index : Usize) (tag : SiteTag)
    (meter : Meter) (valid : Cost.Valid meter) (present : inputAt input index.val = some tag) :
    ∃ result after, dependent_occurrence_shared.read_input input index meter = ok (result, after) ∧ Cost.Valid after ∧
      after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (result = .Ok tag ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  by_cases empty : meter.remaining = 0#usize
  · exact ⟨.Err .Resource, meter, Evaluation.read_input_resource input index meter empty, valid, Nat.le_refl _, rfl,
      Or.inr ⟨rfl, by simp [empty]⟩⟩
  · obtain ⟨after, charged, afterValid, spent, remaining⟩ := Cost.tick_success meter .Input valid (by scalar_tac)
    cases input with
    | Word word =>
        change word.val[index.val]? = some tag at present
        refine ⟨.Ok tag, after, ?_, afterValid, by omega, by omega, Or.inl rfl⟩
        simp [Evaluation.read_input_word word index meter after charged, present]
    | Address tags =>
        have retained : tags.val[index.val]? = some (.Site tag) := by
          cases located : tags.val[index.val]? with
          | none => simp [inputAt, located] at present
          | some actual =>
              cases actual with
              | Stop => simp [inputAt, located] at present
              | Site observed =>
                  have same : observed = tag := by simpa only [inputAt, located, Option.some.injEq] using present
                  subst observed
                  rfl
        refine ⟨.Ok tag, after, ?_, afterValid, by omega, by omega, Or.inl rfl⟩
        simp [Evaluation.read_input_address tags index meter after charged, retained]

private theorem successor_of_advance (value next : Usize) (advanced : next.val = value.val + 1) :
    dependent_occurrence_shared.successor value = ok (.Ok next) := by
  have nextBound : next.val ≤ Usize.max := by scalar_tac
  have bound : value.val < Usize.max := by omega
  obtain ⟨other, returned, observed⟩ := successor_success value bound
  have same : other = next := UScalar.eq_of_val_eq (observed.trans advanced.symm)
  simpa only [same] using returned

private theorem max_release_of_value (first second result : Usize)
    (measured : result.val = max first.val second.val) :
    dependent_occurrence_shared.max_release first second = ok result := by
  obtain ⟨other, returned, observed⟩ := max_release_total first second
  have same : other = result := UScalar.eq_of_val_eq (observed.trans measured.symm)
  simpa only [same] using returned


private theorem step_executes {level : Level} {input : OccSharedPathInput} {cursor : WalkCursor} {walked : Walked}
    (edge : StepEdge level input cursor walked) (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after, dependent_occurrence_shared.walk_step level input cursor meter = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (result = .Ok walked ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  obtain ⟨nodeResult, nodeMeter, charged, nodeValid, nodeBound, nodeCost, nodeOutcome⟩ :=
    tick_ready meter .Node valid
  rcases nodeOutcome with accepted | ⟨refused, zero⟩
  · rw [accepted] at charged
    have finish (result : core.result.Result Walked OccSharedError) (after : Meter)
        (returned : dependent_occurrence_shared.walk_step level input cursor meter = ok (result, after))
        (afterValid : Cost.Valid after) (bounded : after.remaining.val ≤ nodeMeter.remaining.val)
        (conserved : after.work.spent.val + after.remaining.val = nodeMeter.work.spent.val + nodeMeter.remaining.val)
        (meaning : result = .Ok walked ∨ result = .Err .Resource ∧ after.remaining.val = 0) :
        ∃ result after, dependent_occurrence_shared.walk_step level input cursor meter = ok (result, after) ∧
          Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
          after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
          (result = .Ok walked ∨ result = .Err .Resource ∧ after.remaining.val = 0) :=
      ⟨result, after, returned, afterValid, by omega, by omega, meaning⟩
    cases edge with
    | @emitted emitted slot next release located read advanced released =>
        obtain ⟨readResult, after, readCall, afterValid, readBound, readCost, readOutcome⟩ :=
          read_input_present input cursor.cursor .Emit nodeMeter nodeValid read
        rcases readOutcome with acceptedRead | ⟨refusedRead, zero⟩
        · rw [acceptedRead] at readCall
          have advance := successor_of_advance cursor.cursor next advanced
          have measured := max_release_of_value cursor.release emitted release released
          apply finish (.Ok (.Done ⟨next, slot, release⟩)) after _ afterValid readBound readCost (Or.inl rfl)
          simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
          core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, located, readCall, dependent_occurrence_shared.site_tag_equal, advance, measured,
            core.result.Result.Insts.CoreOpsTry.branch]
        · rw [refusedRead] at readCall
          apply finish (.Err .Resource) after _ afterValid readBound readCost (Or.inr ⟨rfl, zero⟩)
          simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
          core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, located, readCall, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | @left left right next located read advanced =>
        obtain ⟨readResult, after, readCall, afterValid, readBound, readCost, readOutcome⟩ :=
          read_input_present input cursor.cursor .Left nodeMeter nodeValid read
        rcases readOutcome with acceptedRead | ⟨refusedRead, zero⟩
        · rw [acceptedRead] at readCall
          have advance := successor_of_advance cursor.cursor next advanced
          apply finish (.Ok (.Continue ⟨left, next, cursor.release⟩)) after _ afterValid readBound readCost (Or.inl rfl)
          simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
          core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, located, readCall, advance,
            core.result.Result.Insts.CoreOpsTry.branch]
        · rw [refusedRead] at readCall
          apply finish (.Err .Resource) after _ afterValid readBound readCost (Or.inr ⟨rfl, zero⟩)
          simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
          core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, located, readCall, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | @right left right next located read advanced =>
        obtain ⟨readResult, after, readCall, afterValid, readBound, readCost, readOutcome⟩ :=
          read_input_present input cursor.cursor .Right nodeMeter nodeValid read
        rcases readOutcome with acceptedRead | ⟨refusedRead, zero⟩
        · rw [acceptedRead] at readCall
          have advance := successor_of_advance cursor.cursor next advanced
          apply finish (.Ok (.Continue ⟨right, next, cursor.release⟩)) after _ afterValid readBound readCost (Or.inl rfl)
          simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
          core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, located, readCall, advance,
            core.result.Result.Insts.CoreOpsTry.branch]
        · rw [refusedRead] at readCall
          apply finish (.Err .Resource) after _ afterValid readBound readCost (Or.inr ⟨rfl, zero⟩)
          simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
          core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, located, readCall, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | @gated gated child next release located read advanced released =>
        obtain ⟨readResult, after, readCall, afterValid, readBound, readCost, readOutcome⟩ :=
          read_input_present input cursor.cursor .Gate nodeMeter nodeValid read
        rcases readOutcome with acceptedRead | ⟨refusedRead, zero⟩
        · rw [acceptedRead] at readCall
          have advance := successor_of_advance cursor.cursor next advanced
          have measured := max_release_of_value cursor.release gated release released
          apply finish (.Ok (.Continue ⟨child, next, release⟩)) after _ afterValid readBound readCost (Or.inl rfl)
          simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
          core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, located, readCall, dependent_occurrence_shared.site_tag_equal, advance, measured,
            core.result.Result.Insts.CoreOpsTry.branch]
        · rw [refusedRead] at readCall
          apply finish (.Err .Resource) after _ afterValid readBound readCost (Or.inr ⟨rfl, zero⟩)
          simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
          core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, located, readCall, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | @captured entries position identifier next release capture located read entry retained advanced released =>
        obtain ⟨readResult, readMeter, readCall, readValid, readBound, readCost, readOutcome⟩ :=
          read_input_present input cursor.cursor (.Capture position) nodeMeter nodeValid read
        rcases readOutcome with acceptedRead | ⟨refusedRead, zero⟩
        · rw [acceptedRead] at readCall
          obtain ⟨entryResult, entryMeter, entryTick, entryValid, entryBound, entryCost, entryOutcome⟩ :=
            tick_ready readMeter .Table readValid
          rcases entryOutcome with acceptedEntry | ⟨refusedEntry, zero⟩
          · rw [acceptedEntry] at entryTick
            obtain ⟨captureResult, captureMeter, captureTick, captureValid, captureBound, captureCost, captureOutcome⟩ :=
              tick_ready entryMeter .Table entryValid
            rcases captureOutcome with acceptedCapture | ⟨refusedCapture, zero⟩
            · rw [acceptedCapture] at captureTick
              have advance := successor_of_advance cursor.cursor next advanced
              have measured := max_release_of_value cursor.release capture.release release released
              apply finish (.Ok (.Continue ⟨capture.child, next, release⟩)) captureMeter _ captureValid
                (by omega) (by omega) (Or.inl rfl)
              simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
                core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                located, readCall, entryTick, entry, captureTick, retained, advance, measured,
                core.result.Result.Insts.CoreOpsTry.branch]
            · rw [refusedCapture] at captureTick
              apply finish (.Err .Resource) captureMeter _ captureValid (by omega) (by omega) (Or.inr ⟨rfl, zero⟩)
              simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
                core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                located, readCall, entryTick, entry, captureTick,
                core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
          · rw [refusedEntry] at entryTick
            apply finish (.Err .Resource) entryMeter _ entryValid (by omega) (by omega) (Or.inr ⟨rfl, zero⟩)
            simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
              core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
              located, readCall, entryTick, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        · rw [refusedRead] at readCall
          apply finish (.Err .Resource) readMeter _ readValid readBound readCost (Or.inr ⟨rfl, zero⟩)
          simp [dependent_occurrence_shared.walk_step, charged, alloc.vec.Vec.deref,
            core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
            located, readCall, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · rw [refused] at charged
    refine ⟨.Err .Resource, nodeMeter, ?_, nodeValid, nodeBound, nodeCost, Or.inr ⟨rfl, zero⟩⟩
    simp [dependent_occurrence_shared.walk_step, charged, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]


private theorem input_length_bounded (input : OccSharedPathInput) : inputLength input ≤ Usize.max := by
  cases input with
  | Word word => exact word.property
  | Address tags => exact tags.property

private theorem reads_tail (input : OccSharedPathInput) (start next : Usize) (head : SiteTag) (tail : List SiteTag)
    (advanced : next.val = start.val + 1)
    (reads : ∀ point : Fin (head :: tail).length,
      inputAt input (start.val + point.val) = some ((head :: tail).get point)) :
    ∀ point : Fin tail.length, inputAt input (next.val + point.val) = some (tail.get point) := by
  intro point
  have bound : point.val + 1 < (head :: tail).length := by simp only [List.length_cons]; omega
  have retained := reads ⟨point.val + 1, bound⟩
  simpa [advanced, Nat.add_assoc, Nat.add_comm 1 point.val] using retained

private theorem shape_parse_nil {width : Nat} (shape : SharedSource.Shape width) : shape.parse [] = none := by
  cases shape <;> simp [SharedSource.Shape.parse]

private theorem parse_step_witness {ctx : Context} (level : Level) (input : OccSharedPathInput)
    (cursor : WalkCursor) (word : List SiteTag) (formed : (Maps.level level).Valid ctx)
    (reads : ∀ point : Fin word.length,
      inputAt input (cursor.cursor.val + point.val) = some (word.get point))
    (parsed : (((Maps.level level).unfold (cursor.node.val + 1) cursor.node.val).parse
      (word.map Maps.siteTag)).isSome) :
    ∃ walked, StepEdge level input cursor walked ∧
      match walked with
      | .Done result => result.end.val = cursor.cursor.val + word.length
      | .Continue next => ∃ tail : List SiteTag,
          (∀ point : Fin tail.length,
            inputAt input (next.cursor.val + point.val) = some (tail.get point)) ∧
          (((Maps.level level).unfold (next.node.val + 1) next.node.val).parse (tail.map Maps.siteTag)).isSome ∧
          next.cursor.val + tail.length = cursor.cursor.val + word.length := by
  cases word with
  | nil => simp [shape_parse_nil] at parsed
  | cons tag tail =>
      have first : inputAt input cursor.cursor.val = some tag := by simpa using reads ⟨0, by simp⟩
      have inputBound := inputAt_bound input cursor.cursor.val tag first
      have maximum := input_length_bounded input
      obtain ⟨next, _, advanced⟩ := successor_success cursor.cursor (by omega)
      have tailReads := reads_tail input cursor.cursor next tag tail advanced reads
      cases located : level.nodes.val[cursor.node.val]? with
      | none =>
          simp [SharedSource.Level.unfold, Maps.level, located, SharedSource.Shape.parse] at parsed
      | some node =>
          have mapped : (Maps.level level).nodes[cursor.node.val]? = some (Maps.node node) := by
            simpa [Maps.level] using congrArg (Option.map Maps.node) located
          have checked := formed.nodes cursor.node.val _ mapped
          cases node with
          | Empty =>
              simp [SharedSource.Level.unfold, mapped, Maps.node, SharedSource.Shape.parse] at parsed
          | Emit emitted slot =>
              change slot.val < (Maps.level level).emissions.length at checked
              cases tag with
              | Emit =>
                  cases tail with
                  | nil =>
                      obtain ⟨release, _, released⟩ := max_release_total cursor.release emitted
                      refine ⟨.Done ⟨next, slot, release⟩, StepEdge.emitted located first advanced released, ?_⟩
                      simp only [List.length_singleton]
                      exact advanced
                  | cons head rest =>
                      simp [SharedSource.Level.unfold, mapped, Maps.node, checked,
                        SharedSource.Shape.parse, Maps.siteTag] at parsed
              | Left | Right | Gate | Capture _ =>
                  simp [SharedSource.Level.unfold, mapped, Maps.node, checked,
                    SharedSource.Shape.parse, Maps.siteTag] at parsed
          | Choice left right =>
              change left.val < cursor.node.val ∧ right.val < cursor.node.val at checked
              cases tag with
              | Left =>
                  have retained : (((Maps.level level).unfold cursor.node.val left.val).parse
                      (tail.map Maps.siteTag)).isSome := by
                    simpa [SharedSource.Level.unfold, mapped, Maps.node, SharedSource.Shape.parse, Maps.siteTag] using parsed
                  rw [← unfold_child (Maps.level level) formed cursor.node.val left.val checked.1] at retained
                  refine ⟨.Continue ⟨left, next, cursor.release⟩, StepEdge.left located first advanced, tail, tailReads, retained, ?_⟩
                  simp only [List.length_cons]
                  omega
              | Right =>
                  have retained : (((Maps.level level).unfold cursor.node.val right.val).parse
                      (tail.map Maps.siteTag)).isSome := by
                    simpa [SharedSource.Level.unfold, mapped, Maps.node, SharedSource.Shape.parse, Maps.siteTag] using parsed
                  rw [← unfold_child (Maps.level level) formed cursor.node.val right.val checked.2] at retained
                  refine ⟨.Continue ⟨right, next, cursor.release⟩, StepEdge.right located first advanced, tail, tailReads, retained, ?_⟩
                  simp only [List.length_cons]
                  omega
              | Gate | Capture _ | Emit =>
                  simp [SharedSource.Level.unfold, mapped, Maps.node, SharedSource.Shape.parse, Maps.siteTag] at parsed
          | Gate gated child =>
              change child.val < cursor.node.val at checked
              cases tag with
              | Gate =>
                  have retained : (((Maps.level level).unfold cursor.node.val child.val).parse
                      (tail.map Maps.siteTag)).isSome := by
                    simpa [SharedSource.Level.unfold, mapped, Maps.node, SharedSource.Shape.parse, Maps.siteTag] using parsed
                  rw [← unfold_child (Maps.level level) formed cursor.node.val child.val checked] at retained
                  obtain ⟨release, _, released⟩ := max_release_total cursor.release gated
                  refine ⟨.Continue ⟨child, next, release⟩, StepEdge.gated located first advanced released, tail, tailReads, retained, ?_⟩
                  simp only [List.length_cons]
                  omega
              | Left | Right | Capture _ | Emit =>
                  simp [SharedSource.Level.unfold, mapped, Maps.node, SharedSource.Shape.parse, Maps.siteTag] at parsed
          | Captured entries =>
              change ∀ entry ∈ entries.val.map (·.val), ∃ capture,
                (Maps.level level).captures[entry]? = some capture ∧ capture.child < cursor.node.val at checked
              cases tag with
              | Capture position =>
                  cases entryLookup : entries.val[position.val]? with
                  | none =>
                      simp [SharedSource.Level.unfold, Maps.level, located, Maps.node,
                        SharedSource.Shape.parse, Maps.siteTag, entryLookup] at parsed
                  | some identifier =>
                      have member : identifier.val ∈ entries.val.map (·.val) :=
                        List.mem_map.mpr ⟨identifier, List.mem_of_getElem? entryLookup, rfl⟩
                      obtain ⟨capture, stored, rank⟩ := checked identifier.val member
                      have nativeStored : ∃ rawCapture, level.captures.val[identifier.val]? = some rawCapture ∧
                          Maps.capture rawCapture = capture := by
                        apply Option.map_eq_some_iff.mp
                        simpa [Maps.level] using stored
                      obtain ⟨rawCapture, kept, mappedCapture⟩ := nativeStored
                      have backward : rawCapture.child.val < cursor.node.val := by
                        simpa only [← mappedCapture, Maps.capture] using rank
                      have retained : (((Maps.level level).unfold cursor.node.val rawCapture.child.val).parse
                          (tail.map Maps.siteTag)).isSome := by
                        simpa [SharedSource.Level.unfold, Maps.level, located, Maps.node,
                          SharedSource.Shape.parse, Maps.siteTag, entryLookup, kept, Maps.capture] using parsed
                      rw [← unfold_child (Maps.level level) formed cursor.node.val rawCapture.child.val backward] at retained
                      obtain ⟨release, _, released⟩ := max_release_total cursor.release rawCapture.release
                      refine ⟨.Continue ⟨rawCapture.child, next, release⟩,
                        StepEdge.captured located first entryLookup kept advanced released, tail, tailReads, retained, ?_⟩
                      simp only [List.length_cons]
                      omega
              | Left | Right | Gate | Emit =>
                  simp [SharedSource.Level.unfold, mapped, Maps.node, SharedSource.Shape.parse, Maps.siteTag] at parsed


private theorem walk_site_loop_complete {ctx : Context} (level : Level) (input : OccSharedPathInput)
    (cursor : WalkCursor) (word : List SiteTag) (meter : Meter) (valid : Cost.Valid meter)
    (formed : (Maps.level level).Valid ctx)
    (reads : ∀ point : Fin word.length,
      inputAt input (cursor.cursor.val + point.val) = some (word.get point))
    (parsed : (((Maps.level level).unfold (cursor.node.val + 1) cursor.node.val).parse
      (word.map Maps.siteTag)).isSome) :
    ∃ result after, dependent_occurrence_shared.walk_site_loop level input meter cursor = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      ((∃ resultParsed, result = .Ok resultParsed ∧ resultParsed.end.val = cursor.cursor.val + word.length) ∨
        result = .Err .Resource ∧ after.remaining.val = 0) := by
  let invariant (state : Meter × WalkCursor) : Prop :=
    Cost.Valid state.1 ∧ state.1.remaining.val ≤ meter.remaining.val ∧
      state.1.work.spent.val + state.1.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      ∃ tail : List SiteTag,
        (∀ point : Fin tail.length,
          inputAt input (state.2.cursor.val + point.val) = some (tail.get point)) ∧
        (((Maps.level level).unfold (state.2.node.val + 1) state.2.node.val).parse
          (tail.map Maps.siteTag)).isSome ∧
        state.2.cursor.val + tail.length = cursor.cursor.val + word.length
  let post (output : (core.result.Result Parsed OccSharedError) × Meter) : Prop :=
    Cost.Valid output.2 ∧ output.2.remaining.val ≤ meter.remaining.val ∧
      output.2.work.spent.val + output.2.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      ((∃ resultParsed, output.1 = .Ok resultParsed ∧ resultParsed.end.val = cursor.cursor.val + word.length) ∨
        output.1 = .Err .Resource ∧ output.2.remaining.val = 0)
  have specification : dependent_occurrence_shared.walk_site_loop level input meter cursor ⦃ post ⦄ := by
    unfold dependent_occurrence_shared.walk_site_loop
    apply loop.spec_decr_nat (inv := invariant) (measure := fun (_, position) => position.node.val)
    · rintro ⟨current, position⟩ ⟨currentValid, currentRemaining, currentConserved, tail, tailReads, tailParsed, span⟩
      dsimp only at currentValid currentRemaining currentConserved tailReads tailParsed span
      obtain ⟨walked, edge, expected⟩ := parse_step_witness level input position tail formed tailReads tailParsed
      obtain ⟨result, after, returned, afterValid, remaining, conserved, outcome⟩ :=
        step_executes edge current currentValid
      dsimp only
      rcases outcome with accepted | ⟨refused, zero⟩
      · rw [accepted] at returned
        cases walked with
        | Done resultParsed =>
            change resultParsed.end.val = position.cursor.val + tail.length at expected
            rw [dependent_occurrence_shared.walk_site_loop.body, returned]
            simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
            change post (.Ok resultParsed, after)
            dsimp only [post]
            exact ⟨afterValid, by omega, by omega, Or.inl ⟨resultParsed, rfl, by omega⟩⟩
        | Continue next =>
            obtain ⟨nextTail, nextReads, nextParsed, nextSpan⟩ := expected
            have progress := walk_step_progress level input position next current after currentValid formed returned
            rw [dependent_occurrence_shared.walk_site_loop.body, returned]
            simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
            change invariant (after, next) ∧ next.node.val < position.node.val
            dsimp only [invariant]
            exact ⟨⟨afterValid, by omega, by omega, nextTail, nextReads, nextParsed, by omega⟩, progress.1⟩
      · rw [refused] at returned
        rw [dependent_occurrence_shared.walk_site_loop.body, returned]
        simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        change post (.Err .Resource, after)
        dsimp only [post]
        exact ⟨afterValid, by omega, by omega, Or.inr ⟨rfl, zero⟩⟩
    · exact ⟨valid, Nat.le_refl _, rfl, word, reads, parsed, rfl⟩
  obtain ⟨⟨result, after⟩, returned, checked⟩ := spec_imp_exists specification
  exact ⟨result, after, returned, checked⟩


private theorem assoc_parts_executes (level : Level) (first second third inner : Usize)
    (outer : level.nodes.val[level.base.val]? = some (.Choice inner third))
    (inside : level.nodes.val[inner.val]? = some (.Choice first second))
    (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after, dependent_occurrence_shared.assoc_parts level meter = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (result = .Ok (first, second, third) ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  obtain ⟨outerResult, outerMeter, outerCall, outerValid, outerBound, outerCost, outerOutcome⟩ :=
    tick_ready meter .Table valid
  rcases outerOutcome with acceptedOuter | ⟨refusedOuter, zero⟩
  · rw [acceptedOuter] at outerCall
    obtain ⟨innerResult, innerMeter, innerCall, innerValid, innerBound, innerCost, innerOutcome⟩ :=
      tick_ready outerMeter .Table outerValid
    rcases innerOutcome with acceptedInner | ⟨refusedInner, zero⟩
    · rw [acceptedInner] at innerCall
      refine ⟨.Ok (first, second, third), innerMeter, ?_, innerValid, by omega, by omega, Or.inl rfl⟩
      simp [dependent_occurrence_shared.assoc_parts, outerCall, innerCall, alloc.vec.Vec.deref,
        core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, outer, inside,
        core.result.Result.Insts.CoreOpsTry.branch]
    · rw [refusedInner] at innerCall
      refine ⟨.Err .Resource, innerMeter, ?_, innerValid, by omega, by omega, Or.inr ⟨rfl, zero⟩⟩
      simp [dependent_occurrence_shared.assoc_parts, outerCall, innerCall, alloc.vec.Vec.deref,
        core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, outer,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · rw [refusedOuter] at outerCall
    refine ⟨.Err .Resource, outerMeter, ?_, outerValid, outerBound, outerCost, Or.inr ⟨rfl, zero⟩⟩
    simp [dependent_occurrence_shared.assoc_parts, outerCall, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]


private theorem start_executes {level : Level} {input : OccSharedPathInput} {start : Usize}
    {menu : Menu} {cursor : WalkCursor} (edge : StartEdge level input start menu cursor)
    (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after, dependent_occurrence_shared.start_site level menu input start meter = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (result = .Ok cursor ∨ result = .Err .Resource ∧ after.remaining.val = 0) := by
  have finish (result : core.result.Result WalkCursor OccSharedError) (after : Meter)
      (returned : dependent_occurrence_shared.start_site level menu input start meter = ok (result, after))
      (afterValid : Cost.Valid after) (bounded : after.remaining.val ≤ meter.remaining.val)
      (conserved : after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val)
      (meaning : result = .Ok cursor ∨ result = .Err .Resource ∧ after.remaining.val = 0) :
      ∃ result after, dependent_occurrence_shared.start_site level menu input start meter = ok (result, after) ∧
        Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
        after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
        (result = .Ok cursor ∨ result = .Err .Resource ∧ after.remaining.val = 0) :=
    ⟨result, after, returned, afterValid, bounded, conserved, meaning⟩
  cases edge with
  | original =>
      exact ⟨.Ok _, meter, rfl, valid, Nat.le_refl _, rfl, Or.inl rfl⟩
  | @assocLeft first second third inner next outer inside read advanced =>
      obtain ⟨partsResult, partsMeter, partsCall, partsValid, partsBound, partsCost, partsOutcome⟩ :=
        assoc_parts_executes level first second third inner outer inside meter valid
      rcases partsOutcome with acceptedParts | ⟨refusedParts, zero⟩
      · rw [acceptedParts] at partsCall
        obtain ⟨nodeResult, nodeMeter, charged, nodeValid, nodeBound, nodeCost, nodeOutcome⟩ :=
          tick_ready partsMeter .Node partsValid
        rcases nodeOutcome with acceptedNode | ⟨refusedNode, zero⟩
        · rw [acceptedNode] at charged
          obtain ⟨readResult, after, readCall, afterValid, readBound, readCost, readOutcome⟩ :=
            read_input_present input start .Left nodeMeter nodeValid read
          rcases readOutcome with acceptedRead | ⟨refusedRead, zero⟩
          · rw [acceptedRead] at readCall
            have advance := successor_of_advance start next advanced
            apply finish (.Ok _) after _ afterValid (by omega) (by omega) (Or.inl rfl)
            simp [dependent_occurrence_shared.start_site, partsCall, charged, readCall, advance,
              core.result.Result.Insts.CoreOpsTry.branch]
          · rw [refusedRead] at readCall
            apply finish (.Err .Resource) after _ afterValid (by omega) (by omega) (Or.inr ⟨rfl, zero⟩)
            simp [dependent_occurrence_shared.start_site, partsCall, charged, readCall,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        · rw [refusedNode] at charged
          apply finish (.Err .Resource) nodeMeter _ nodeValid (by omega) (by omega) (Or.inr ⟨rfl, zero⟩)
          simp [dependent_occurrence_shared.start_site, partsCall, charged,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      · rw [refusedParts] at partsCall
        apply finish (.Err .Resource) partsMeter _ partsValid partsBound partsCost (Or.inr ⟨rfl, zero⟩)
        simp [dependent_occurrence_shared.start_site, partsCall,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | @assocMiddle first second third inner middle next outer inside readFirst advancedFirst readSecond advancedSecond
  | @assocRight first second third inner middle next outer inside readFirst advancedFirst readSecond advancedSecond =>
      obtain ⟨partsResult, partsMeter, partsCall, partsValid, partsBound, partsCost, partsOutcome⟩ :=
        assoc_parts_executes level first second third inner outer inside meter valid
      rcases partsOutcome with acceptedParts | ⟨refusedParts, zero⟩
      · rw [acceptedParts] at partsCall
        obtain ⟨nodeResult, nodeMeter, charged, nodeValid, nodeBound, nodeCost, nodeOutcome⟩ :=
          tick_ready partsMeter .Node partsValid
        rcases nodeOutcome with acceptedNode | ⟨refusedNode, zero⟩
        · rw [acceptedNode] at charged
          obtain ⟨readResult, readMeter, readCall, readValid, readBound, readCost, readOutcome⟩ :=
            read_input_present input start .Right nodeMeter nodeValid readFirst
          rcases readOutcome with acceptedRead | ⟨refusedRead, zero⟩
          · rw [acceptedRead] at readCall
            have advanceFirst := successor_of_advance start middle advancedFirst
            obtain ⟨nextResult, nextMeter, nextTick, nextValid, nextBound, nextCost, nextOutcome⟩ :=
              tick_ready readMeter .Node readValid
            rcases nextOutcome with acceptedNext | ⟨refusedNext, zero⟩
            · rw [acceptedNext] at nextTick
              obtain ⟨tagResult, after, tagCall, afterValid, tagBound, tagCost, tagOutcome⟩ :=
                read_input_present input middle _ nextMeter nextValid readSecond
              rcases tagOutcome with acceptedTag | ⟨refusedTag, zero⟩
              · rw [acceptedTag] at tagCall
                have advanceSecond := successor_of_advance middle next advancedSecond
                apply finish (.Ok _) after _ afterValid (by omega) (by omega) (Or.inl rfl)
                simp [dependent_occurrence_shared.start_site, partsCall, charged, readCall, advanceFirst,
                  nextTick, tagCall, advanceSecond, core.result.Result.Insts.CoreOpsTry.branch]
              · rw [refusedTag] at tagCall
                apply finish (.Err .Resource) after _ afterValid (by omega) (by omega) (Or.inr ⟨rfl, zero⟩)
                simp [dependent_occurrence_shared.start_site, partsCall, charged, readCall, advanceFirst,
                  nextTick, tagCall, core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
            · rw [refusedNext] at nextTick
              apply finish (.Err .Resource) nextMeter _ nextValid (by omega) (by omega) (Or.inr ⟨rfl, zero⟩)
              simp [dependent_occurrence_shared.start_site, partsCall, charged, readCall, advanceFirst,
                nextTick, core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
          · rw [refusedRead] at readCall
            apply finish (.Err .Resource) readMeter _ readValid (by omega) (by omega) (Or.inr ⟨rfl, zero⟩)
            simp [dependent_occurrence_shared.start_site, partsCall, charged, readCall,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        · rw [refusedNode] at charged
          apply finish (.Err .Resource) nodeMeter _ nodeValid (by omega) (by omega) (Or.inr ⟨rfl, zero⟩)
          simp [dependent_occurrence_shared.start_site, partsCall, charged,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      · rw [refusedParts] at partsCall
        apply finish (.Err .Resource) partsMeter _ partsValid partsBound partsCost (Or.inr ⟨rfl, zero⟩)
        simp [dependent_occurrence_shared.start_site, partsCall,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | @swapFirst entries identifier next capture outer count read entry kept advanced
  | @swapSecond entries identifier next capture outer count read entry kept advanced =>
      have countNative : alloc.vec.Vec.len entries = 2#usize := by apply UScalar.eq_of_val_eq; simpa using count
      obtain ⟨nodeResult, nodeMeter, charged, nodeValid, nodeBound, nodeCost, nodeOutcome⟩ :=
        tick_ready meter .Node valid
      rcases nodeOutcome with acceptedNode | ⟨refusedNode, zero⟩
      · rw [acceptedNode] at charged
        obtain ⟨readResult, readMeter, readCall, readValid, readBound, readCost, readOutcome⟩ :=
          read_input_present input start _ nodeMeter nodeValid read
        rcases readOutcome with acceptedRead | ⟨refusedRead, zero⟩
        · rw [acceptedRead] at readCall
          obtain ⟨entryResult, entryMeter, entryTick, entryValid, entryBound, entryCost, entryOutcome⟩ :=
            tick_ready readMeter .Table readValid
          rcases entryOutcome with acceptedEntry | ⟨refusedEntry, zero⟩
          · rw [acceptedEntry] at entryTick
            obtain ⟨captureResult, after, captureTick, afterValid, captureBound, captureCost, captureOutcome⟩ :=
              tick_ready entryMeter .Table entryValid
            rcases captureOutcome with acceptedCapture | ⟨refusedCapture, zero⟩
            · rw [acceptedCapture] at captureTick
              have advance := successor_of_advance start next advanced
              apply finish (.Ok _) after _ afterValid (by omega) (by omega) (Or.inl rfl)
              simp [dependent_occurrence_shared.start_site, charged, alloc.vec.Vec.deref,
                core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, outer,
                countNative, readCall, entryTick, entry, captureTick, kept, advance,
                core.result.Result.Insts.CoreOpsTry.branch]
            · rw [refusedCapture] at captureTick
              apply finish (.Err .Resource) after _ afterValid (by omega) (by omega) (Or.inr ⟨rfl, zero⟩)
              simp [dependent_occurrence_shared.start_site, charged, alloc.vec.Vec.deref,
                core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, outer,
                countNative, readCall, entryTick, entry, captureTick,
                core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
          · rw [refusedEntry] at entryTick
            apply finish (.Err .Resource) entryMeter _ entryValid (by omega) (by omega) (Or.inr ⟨rfl, zero⟩)
            simp [dependent_occurrence_shared.start_site, charged, alloc.vec.Vec.deref,
              core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, outer,
              countNative, readCall, entryTick, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        · rw [refusedRead] at readCall
          apply finish (.Err .Resource) readMeter _ readValid (by omega) (by omega) (Or.inr ⟨rfl, zero⟩)
          simp [dependent_occurrence_shared.start_site, charged, alloc.vec.Vec.deref,
            core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, outer, countNative,
            readCall, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      · rw [refusedNode] at charged
        apply finish (.Err .Resource) nodeMeter _ nodeValid nodeBound nodeCost (Or.inr ⟨rfl, zero⟩)
        simp [dependent_occurrence_shared.start_site, charged, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]


private theorem start_shape_witness {ctx : Context} (level : Level) (menu : Menu)
    (input : OccSharedPathInput) (start : Usize) (word : List SiteTag)
    (formed : (Maps.level level).Valid ctx)
    (menuValid : (Maps.menu menu).Valid (Maps.level level))
    (reads : ∀ point : Fin word.length,
      inputAt input (start.val + point.val) = some (word.get point))
    (parsed : (((Maps.level level).actualShape (Maps.menu menu)).parse
      (word.map Maps.siteTag)).isSome) :
    ∃ cursor, StartEdge level input start menu cursor ∧
      ∃ tail : List SiteTag,
        (∀ point : Fin tail.length,
          inputAt input (cursor.cursor.val + point.val) = some (tail.get point)) ∧
        (((Maps.level level).unfold (cursor.node.val + 1) cursor.node.val).parse
          (tail.map Maps.siteTag)).isSome ∧
        cursor.cursor.val + tail.length = start.val + word.length := by
  cases menu with
  | Original =>
      refine ⟨⟨level.base, start, 0#usize⟩, StartEdge.original, word, reads, ?_, rfl⟩
      change (((Maps.level level).unfold (Maps.level level).nodes.length level.base.val).parse
        (word.map Maps.siteTag)).isSome at parsed
      rw [← unfold_child (Maps.level level) formed (Maps.level level).nodes.length level.base.val formed.base] at parsed
      exact parsed
  | HeadAssoc =>
      obtain ⟨first, second, third, inner, outer, inside⟩ := assoc_raw_shape level menuValid
      have outerMapped : (Maps.level level).nodes[level.base.val]? =
          some (.choice inner.val third.val) := by
        simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) outer
      have insideMapped : (Maps.level level).nodes[inner.val]? =
          some (.choice first.val second.val) := by
        simpa [Maps.level, Maps.node] using congrArg (Option.map Maps.node) inside
      have shape := assoc_shape (Maps.level level) formed
        first.val second.val third.val inner.val outerMapped insideMapped
      change (((Maps.level level).actualShape .headAssoc).parse (word.map Maps.siteTag)).isSome at parsed
      rw [shape] at parsed
      cases word with
      | nil => simp [SharedSource.Shape.parse] at parsed
      | cons tag tail =>
          have read : inputAt input start.val = some tag := by simpa using reads ⟨0, by simp⟩
          have inputBound := inputAt_bound input start.val tag read
          have maximum := input_length_bounded input
          obtain ⟨next, _, advanced⟩ := successor_success start (by omega)
          have tailReads := reads_tail input start next tag tail advanced reads
          cases tag with
          | Left =>
              refine ⟨⟨first, next, 0#usize⟩, StartEdge.assocLeft outer inside read advanced,
                tail, tailReads, ?_, ?_⟩
              · simpa [SharedSource.Shape.parse, Maps.siteTag] using parsed
              · simp only [List.length_cons]; omega
          | Right =>
              cases tail with
              | nil => simp [SharedSource.Shape.parse, Maps.siteTag] at parsed
              | cons tag rest =>
                  have readNext : inputAt input next.val = some tag := by
                    simpa using tailReads ⟨0, by simp⟩
                  have nextBound := inputAt_bound input next.val tag readNext
                  obtain ⟨last, _, lastAdvanced⟩ := successor_success next (by omega)
                  have restReads := reads_tail input next last tag rest lastAdvanced tailReads
                  cases tag with
                  | Left =>
                      refine ⟨⟨second, last, 0#usize⟩,
                        StartEdge.assocMiddle outer inside read advanced readNext lastAdvanced,
                        rest, restReads, ?_, ?_⟩
                      · simpa [SharedSource.Shape.parse, Maps.siteTag] using parsed
                      · simp only [List.length_cons]; omega
                  | Right =>
                      refine ⟨⟨third, last, 0#usize⟩,
                        StartEdge.assocRight outer inside read advanced readNext lastAdvanced,
                        rest, restReads, ?_, ?_⟩
                      · simpa [SharedSource.Shape.parse, Maps.siteTag] using parsed
                      · simp only [List.length_cons]; omega
                  | Gate | Capture _ | Emit =>
                      simp [SharedSource.Shape.parse, Maps.siteTag] at parsed
          | Gate | Capture _ | Emit =>
              simp [SharedSource.Shape.parse, Maps.siteTag] at parsed
  | SwapCapturedPair =>
      obtain ⟨entries, outer, count⟩ := swap_raw_shape level menuValid
      obtain ⟨first, second, pair⟩ := List.length_eq_two.mp count
      have outerMapped : (Maps.level level).nodes[level.base.val]? =
          some (.captured [first.val, second.val]) := by
        simpa [Maps.level, Maps.node, pair] using congrArg (Option.map Maps.node) outer
      have checked := formed.nodes level.base.val _ outerMapped
      have firstMember : first.val ∈ [first.val, second.val] := by simp
      have secondMember : second.val ∈ [first.val, second.val] := by simp
      obtain ⟨firstCapture, firstStored, firstRank⟩ := checked first.val firstMember
      obtain ⟨secondCapture, secondStored, secondRank⟩ := checked second.val secondMember
      obtain ⟨rawFirst, firstKept, firstMapped⟩ : ∃ rawCapture,
          level.captures.val[first.val]? = some rawCapture ∧ Maps.capture rawCapture = firstCapture := by
        apply Option.map_eq_some_iff.mp
        simpa [Maps.level] using firstStored
      obtain ⟨rawSecond, secondKept, secondMapped⟩ : ∃ rawCapture,
          level.captures.val[second.val]? = some rawCapture ∧ Maps.capture rawCapture = secondCapture := by
        apply Option.map_eq_some_iff.mp
        simpa [Maps.level] using secondStored
      have firstBackward : rawFirst.child.val < level.base.val := by
        simpa only [← firstMapped, Maps.capture] using firstRank
      have secondBackward : rawSecond.child.val < level.base.val := by
        simpa only [← secondMapped, Maps.capture] using secondRank
      have actualShape : (Maps.level level).actualShape .swapCapturedPair =
          .captured [(rawSecond.release.val, (Maps.level level).unfold (rawSecond.child.val + 1) rawSecond.child.val),
            (rawFirst.release.val, (Maps.level level).unfold (rawFirst.child.val + 1) rawFirst.child.val)] := by
        rw [SharedSource.Level.actualShape, SharedSource.Level.shape]
        change ((Maps.level level).unfold (Maps.level level).nodes.length level.base.val).present .swapCapturedPair = _
        rw [← unfold_child (Maps.level level) formed (Maps.level level).nodes.length level.base.val formed.base]
        conv_lhs => rw [SharedSource.Level.unfold, outerMapped]
        simp only [List.map_cons, List.map_nil, secondStored, firstStored,
          SharedSource.Shape.present, SharedSource.Shape.swapPair]
        rw [← firstMapped, ← secondMapped]
        dsimp only [Maps.capture]
        rw [← unfold_child (Maps.level level) formed level.base.val rawFirst.child.val firstBackward,
          ← unfold_child (Maps.level level) formed level.base.val rawSecond.child.val secondBackward]
      change (((Maps.level level).actualShape .swapCapturedPair).parse (word.map Maps.siteTag)).isSome at parsed
      rw [actualShape] at parsed
      cases word with
      | nil => simp [SharedSource.Shape.parse] at parsed
      | cons tag tail =>
          have read : inputAt input start.val = some tag := by simpa using reads ⟨0, by simp⟩
          have inputBound := inputAt_bound input start.val tag read
          have maximum := input_length_bounded input
          obtain ⟨next, _, advanced⟩ := successor_success start (by omega)
          have tailReads := reads_tail input start next tag tail advanced reads
          cases tag with
          | Capture position =>
              by_cases zero : position.val = 0
              · have same : position = 0#usize := UScalar.eq_of_val_eq (by simpa using zero)
                subst position
                refine ⟨⟨rawSecond.child, next, rawSecond.release⟩,
                  StartEdge.swapFirst outer count read (by simp [pair]) secondKept advanced,
                  tail, tailReads, ?_, ?_⟩
                · simpa [SharedSource.Shape.parse, Maps.siteTag] using parsed
                · simp only [List.length_cons]; omega
              · by_cases one : position.val = 1
                · have same : position = 1#usize := UScalar.eq_of_val_eq (by simpa using one)
                  subst position
                  refine ⟨⟨rawFirst.child, next, rawFirst.release⟩,
                    StartEdge.swapSecond outer count read (by simp [pair]) firstKept advanced,
                    tail, tailReads, ?_, ?_⟩
                  · simpa [SharedSource.Shape.parse, Maps.siteTag] using parsed
                  · simp only [List.length_cons]; omega
                · have beyond : 2 ≤ position.val := by omega
                  have absent : ([(rawSecond.release.val, (Maps.level level).unfold (rawSecond.child.val + 1) rawSecond.child.val),
                      (rawFirst.release.val, (Maps.level level).unfold (rawFirst.child.val + 1) rawFirst.child.val)])[position.val]? = none :=
                    List.getElem?_eq_none (by simpa using beyond)
                  simp [SharedSource.Shape.parse, Maps.siteTag, absent] at parsed
          | Left | Right | Gate | Emit =>
              simp [SharedSource.Shape.parse, Maps.siteTag] at parsed


/-- A complete actual-menu word read at the specified input coordinates runs normally.
    The only possible refusal is exhausted structural work; successful end coordinates
    include every consumed word tag. This accepts arbitrary stale scratch-independent input. -/
theorem walk_site_complete {ctx : Context} (level : Level) (menu : Menu)
    (input : OccSharedPathInput) (start : Usize) (word : List SiteTag)
    (meter : Meter) (valid : Cost.Valid meter)
    (formed : (Maps.level level).Valid ctx)
    (menuValid : (Maps.menu menu).Valid (Maps.level level))
    (reads : ∀ point : Fin word.length,
      inputAt input (start.val + point.val) = some (word.get point))
    (parsed : (((Maps.level level).actualShape (Maps.menu menu)).parse
      (word.map Maps.siteTag)).isSome) :
    ∃ result after, dependent_occurrence_shared.walk_site level menu input start meter = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      ((∃ resultParsed, result = .Ok resultParsed ∧ resultParsed.end.val = start.val + word.length) ∨
        result = .Err .Resource ∧ after.remaining.val = 0) := by
  obtain ⟨cursor, edge, tail, tailReads, tailParsed, span⟩ :=
    start_shape_witness level menu input start word formed menuValid reads parsed
  obtain ⟨startResult, startMeter, started, startValid, startBound, startCost, startOutcome⟩ :=
    start_executes edge meter valid
  rcases startOutcome with accepted | ⟨refused, zero⟩
  · rw [accepted] at started
    obtain ⟨result, after, returned, afterValid, afterBound, afterCost, outcome⟩ :=
      walk_site_loop_complete level input cursor tail startMeter startValid formed tailReads tailParsed
    refine ⟨result, after, ?_, afterValid, by omega, by omega, ?_⟩
    · simp [dependent_occurrence_shared.walk_site, started, returned,
        core.result.Result.Insts.CoreOpsTry.branch]
    · rcases outcome with ⟨resultParsed, matched, ended⟩ | exhausted
      · exact Or.inl ⟨resultParsed, matched, ended.trans span⟩
      · exact Or.inr exhausted
  · rw [refused] at started
    refine ⟨.Err .Resource, startMeter, ?_, startValid, startBound, startCost, Or.inr ⟨rfl, zero⟩⟩
    simp [dependent_occurrence_shared.walk_site, started,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

private theorem path_prefix {source : Source} {layout : Layout} {address : Address}
    {valid : (Maps.source source).Valid} {index : Nat}
    {closure : SharedSource.Closure (Maps.source source) index}
    {input : Usize} {release : Nat} {scratch : Scratch}
    (path : SelectedPath source layout address valid closure input release scratch)
    (depth : Nat) (bound : depth ≤ index) :
    ∃ earlier : SharedSource.Closure (Maps.source source) depth, ∃ earlierInput earlierRelease,
      SelectedPath source layout address valid earlier earlierInput earlierRelease scratch ∧
      earlier.cursor.history = closure.cursor.history.take depth := by
  induction path generalizing depth with
  | initial =>
      have zero : depth = 0 := by omega
      subst depth
      exact ⟨_, 0#usize, 0, SelectedPath.initial, rfl⟩
  | @step stepIndex beforeClosure start oldRelease before after earlier completed position live selected normalize normalized
      finish consumed frame retained observation cells ih =>
      by_cases full : depth = stepIndex + 1
      · subst depth
        refine ⟨_, finish, max oldRelease selected.release,
          SelectedPath.step earlier completed position live selected normalize normalized finish consumed frame
            retained observation cells, ?_⟩
        exact (List.take_of_length_le (by rw [(beforeClosure.advance valid live selected).cursor.length])).symm
      · have bounded : depth ≤ stepIndex := by omega
        obtain ⟨prefixClosure, prefixInput, prefixRelease, prefixPath, history⟩ := ih depth bounded
        refine ⟨prefixClosure, prefixInput, prefixRelease,
          SelectedPath.preserve prefixPath (by intro point; exact cells ⟨point.val, by omega⟩), ?_⟩
        change prefixClosure.cursor.history =
          (beforeClosure.cursor.history ++ [SharedSource.SiteKey.mk beforeClosure.cursor.plan (SharedSource.siteWord selected)]).take depth
        rw [take_snoc_before _ _ depth (by rw [beforeClosure.cursor.length]; exact bounded)]
        exact history
  | @preserve sameIndex sameClosure sameInput sameRelease before after earlier cells ih =>
      obtain ⟨prefixClosure, prefixInput, prefixRelease, prefixPath, history⟩ := ih depth bound
      exact ⟨prefixClosure, prefixInput, prefixRelease,
        SelectedPath.preserve prefixPath (by intro point; exact cells ⟨point.val, by omega⟩), history⟩


private theorem packets_same_cells {ctx : Context} {source : Source} {before after : Scratch}
    {completed : Usize} {snapshot : LawfulPackets ctx}
    (represented : Evaluation.Prefix source before completed snapshot)
    (cells : ∀ point : Fin completed.val, after.frames.val[point.val]? = before.frames.val[point.val]?) :
    Evaluation.Prefix source after completed snapshot := by
  refine ⟨represented.seed_valid, represented.root, represented.length, ?_⟩
  intro family field origin located
  have fieldBound : field < ctx.length := by
    by_contra missing
    have absent : ctx[field]? = none := List.getElem?_eq_none (by omega)
    rw [absent] at located
    cases located
  cases field with
  | zero => exact represented.lookup family 0 origin located
  | succ point =>
      have inside : point < completed.val := by rw [represented.length] at fieldBound; omega
      simpa only [Evaluation.decodedField, Evaluation.retainedPacket, cells ⟨point, inside⟩] using
        represented.lookup family (point + 1) origin located

private theorem packets_snoc_cells {ctx : Context} {source : Source} {before after : Scratch}
    {completed next : Usize} {snapshot : LawfulPackets ctx}
    (represented : Evaluation.Prefix source before completed snapshot)
    {family : Family} {origin : Expr} (annotation : Has ctx origin (.read family.domain))
    (packet : Packet family)
    (agrees : packet.1 = cast (domain_interpret family) (snapshot.eval annotation))
    (frame : Frame) (decoded : Maps.packet frame.packet = some ⟨family, packet⟩)
    (increment : next.val = completed.val + 1)
    (retained : dependent_occurrence_shared.frame_at after completed = ok (.Ok frame))
    (cells : ∀ point : Fin completed.val, after.frames.val[point.val]? = before.frames.val[point.val]?) :
    Evaluation.Prefix source after next (snapshot.snoc annotation packet agrees) := by
  refine ⟨represented.seed_valid, represented.root, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton]
    rw [represented.length, increment]
  · intro lookupFamily field lookupOrigin found
    have fieldBound : field < (ctx ++ [(⟨family, origin⟩ : FieldDecl)]).length := by
      by_contra missing
      have absent : (ctx ++ [(⟨family, origin⟩ : FieldDecl)])[field]? = none := List.getElem?_eq_none (by omega)
      rw [absent] at found
      cases found
    simp only [List.length_append, List.length_singleton] at fieldBound
    by_cases old : field < ctx.length
    · have priorLookup : ctx[field]? = some ⟨lookupFamily, lookupOrigin⟩ :=
        (List.getElem?_append_left old).symm.trans found
      rw [snapshot.lookup_snoc_old annotation packet agrees priorLookup]
      exact (packets_same_cells represented cells).lookup lookupFamily field lookupOrigin priorLookup
    · have fresh : field = ctx.length := by omega
      subst field
      have declaration : (⟨family, origin⟩ : FieldDecl) = ⟨lookupFamily, lookupOrigin⟩ := by
        simpa [List.getElem?_append_right (Nat.le_refl ctx.length)] using found
      have familySame := congrArg FieldDecl.family declaration
      have originSame := congrArg FieldDecl.origin declaration
      dsimp only at familySame originSame
      subst lookupFamily
      subst lookupOrigin
      rw [snapshot.lookup_snoc_fresh annotation packet agrees found, represented.length]
      have observed := retained
      rw [Evaluation.frame_at_exact] at observed
      cases located : after.frames.val[completed.val]? with
      | none => simp [located] at observed
      | some slot =>
          cases kept : slot.value with
          | none => simp [located, kept] at observed
          | some actual =>
              have same : actual = frame := by simpa [located, kept] using observed
              subst actual
              simp [Evaluation.decodedField, Evaluation.retainedPacket, located, kept, decoded]


private theorem path_packets {source : Source} {layout : Layout} {address : Address}
    {valid : (Maps.source source).Valid} {index : Nat}
    {closure : SharedSource.Closure (Maps.source source) index}
    {input : Usize} {release : Nat} {scratch : Scratch}
    (path : SelectedPath source layout address valid closure input release scratch)
    (completed : Usize) (position : completed.val = index) :
    Evaluation.Prefix source scratch completed closure.snapshot := by
  induction path generalizing completed with
  | initial =>
      have nativeZero : completed = 0#usize := UScalar.eq_of_val_eq (by simpa using position)
      subst completed
      exact Evaluation.Prefix.initial source _ valid.seed
  | @step stepIndex beforeClosure start oldRelease before after earlier oldCount oldPosition live selected normalize normalized
      finish consumed frame retained observation cells ih =>
      have priorPackets := ih oldCount oldPosition
      let level := (Maps.source source).levelRecord stepIndex
      let formed := valid.levels stepIndex level ((Maps.source source).levelRecord_lookup stepIndex live)
      let annotation := level.declaration.originFormed formed.declaration
      let producer := level.actualFormed formed (beforeClosure.cursor.callData valid live).menu
      let packet := Nested.whole annotation beforeClosure.snapshot
        (Nested.childAt annotation producer beforeClosure.snapshot selected)
      have decoded : Maps.packet frame.packet = some ⟨level.declaration.family, packet⟩ := by
        have exactPacket := Nested.whole_childAt annotation producer beforeClosure.snapshot selected
        dsimp only [packet]
        rw [exactPacket]
        exact observation.2.2.2.2.2.2
      have published := packets_snoc_cells priorPackets annotation packet rfl frame decoded
        (by omega : completed.val = oldCount.val + 1) retained
        (by intro point; exact cells ⟨point.val, by omega⟩)
      change Evaluation.Prefix source after completed
        (Nested.extendAt annotation producer beforeClosure.snapshot selected) at published
      exact prefix_context_cast ((Maps.source source).contextAt_succ stepIndex level
        ((Maps.source source).levelRecord_lookup stepIndex live)).symm source after completed _ published
  | @preserve sameIndex sameClosure sameInput sameRelease before after earlier cells ih =>
      exact packets_same_cells (ih completed position) (by intro point; exact cells ⟨point.val, by omega⟩)


private theorem path_release {source : Source} {layout : Layout} {address : Address}
    {valid : (Maps.source source).Valid} {index : Nat}
    {closure : SharedSource.Closure (Maps.source source) index}
    {input : Usize} {release : Nat} {scratch : Scratch}
    (path : SelectedPath source layout address valid closure input release scratch)
    (prior : Usize) (last : prior.val + 1 = index) :
    ∃ frame, dependent_occurrence_shared.frame_at scratch prior = ok (.Ok frame) ∧
      frame.accumulated_release.val = release := by
  induction path with
  | initial => omega
  | @step stepIndex beforeClosure start oldRelease before after earlier completed position live selected normalize normalized
      finish consumed frame retained observation cells ih =>
      have native : prior = completed := UScalar.eq_of_val_eq (by omega)
      exact ⟨frame, by simpa only [native] using retained, observation.2.2.2.2.1⟩
  | @preserve sameIndex sameClosure sameInput sameRelease before after earlier cells ih =>
      obtain ⟨frame, found, observed⟩ := ih last
      exact ⟨frame, (frame_at_prefix_eq before after prior sameIndex (by omega) cells).trans found, observed⟩


private theorem path_zero_release {source : Source} {layout : Layout} {address : Address}
    {valid : (Maps.source source).Valid} {index : Nat}
    {closure : SharedSource.Closure (Maps.source source) index}
    {input : Usize} {release : Nat} {scratch : Scratch}
    (path : SelectedPath source layout address valid closure input release scratch)
    (zero : index = 0) : release = 0 := by
  induction path with
  | initial => rfl
  | step => omega
  | preserve earlier cells ih => exact ih zero

private theorem view_frame_from_raw (view : CutView) (index : Usize) (frame : Frame)
    (inside : index.val < (visibleCount view).val)
    (retained : dependent_occurrence_shared.frame_at view.run.scratch index = ok (.Ok frame)) :
    dependent_occurrence_shared.frame view index = ok (some frame) := by
  rw [Evaluation.frame_at_exact] at retained
  have loaded : ((view.run.scratch.frames.val[index.val]?).bind (·.value)) = some frame := by
    cases observed : (view.run.scratch.frames.val[index.val]?).bind (·.value) with
    | none => simp [observed] at retained
    | some actual =>
        have same : actual = frame := by simpa [observed] using retained
        cases same
        rfl
  simp [frame_lookup, inside, loaded]

private theorem path_visible_release {source : Source} {layout : Layout} {address : Address}
    {valid : (Maps.source source).Valid} {view : CutView}
    {closure : SharedSource.Closure (Maps.source source) (visibleCount view).val}
    {input : Usize} {release : Nat}
    (path : SelectedPath source layout address valid closure input release view.run.scratch) :
    ∃ released : Usize, dependent_occurrence_shared.release view = ok released ∧ released.val = release := by
  by_cases zero : (visibleCount view).val = 0
  · have nativeZero : visibleCount view = 0#usize := UScalar.eq_of_val_eq (by simpa using zero)
    exact ⟨0#usize, release_zero view nativeZero, by change 0 = release; exact (path_zero_release path zero).symm⟩
  · obtain ⟨prior, subtracted, value⟩ := spec_imp_exists
      (Usize.sub_spec (x := visibleCount view) (y := 1#usize) (by scalar_tac))
    have last : prior.val + 1 = (visibleCount view).val := by have := value.1; scalar_tac
    obtain ⟨frame, found, measured⟩ := path_release path prior last
    have returned := view_frame_from_raw view prior frame (by omega) found
    exact ⟨frame.accumulated_release, release_of_last view prior frame (by omega) returned, measured⟩


private theorem parseToken_restrict_word {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Nested.Supplied formed snapshot)
    (first second : Nat) (bound : first ≤ second) (token : (supplied.take second).Token) :
    ∃ rest, SharedSource.parseToken (supplied.take first)
      (SharedSource.tokenWord (supplied.take second) token) =
        some (supplied.restrictCut first second bound token, rest) := by
  induction supplied generalizing first second with
  | done => exact ⟨[], rfl⟩
  | call annotation prescribed body snapshot actual compatible next ih =>
      cases first with
      | zero => exact ⟨_, rfl⟩
      | succ first =>
          cases second with
          | zero => omega
          | succ second =>
              obtain ⟨rest, parsed⟩ := ih token.1 first second (Nat.le_of_succ_le_succ bound) token.2
              refine ⟨rest, ?_⟩
              simp only [Nested.Supplied.take, SharedSource.tokenWord, SharedSource.parseToken]
              simp only [SharedSource.parseSite_word]
              rw [parsed]
              rfl

private theorem restrict_token_of_prefix {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Nested.Supplied formed snapshot)
    (first second : Nat) (bound : first ≤ second)
    (early : (supplied.take first).Token) (late : (supplied.take second).Token)
    (words : (SharedSource.tokenWord (supplied.take first) early).IsPrefix
      (SharedSource.tokenWord (supplied.take second) late)) :
    supplied.restrictCut first second bound late = early := by
  obtain ⟨suffix, same⟩ := words
  obtain ⟨rest, parsed⟩ := parseToken_restrict_word supplied first second bound late
  rw [← same, SharedSource.parseToken_word] at parsed
  exact (congrArg Prod.fst (Option.some.inj parsed)).symm

private theorem saturated_token {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Nested.Supplied formed snapshot)
    (first second : Nat) (depth : first = code.depth) (full : code.depth ≤ second)
    (token : (supplied.take first).Token) :
    ∃ later : (supplied.take second).Token,
      SharedSource.tokenWord (supplied.take second) later = SharedSource.tokenWord (supplied.take first) token ∧
      (supplied.take second).release later = (supplied.take first).release token ∧
      HEq ((supplied.take second).final later) ((supplied.take first).final token) := by
  subst first
  induction supplied generalizing second with
  | done => exact ⟨(), rfl, rfl, HEq.rfl⟩
  | call annotation prescribed body snapshot actual compatible next ih =>
      cases second with
      | zero => simp [Nested.Code.depth] at full
      | succ second =>
          obtain ⟨tail, words, released, final⟩ := ih token.1 second (Nat.le_of_succ_le_succ full) token.2
          refine ⟨⟨token.1, tail⟩, ?_, ?_, final⟩
          · exact congrArg (List.append (SharedSource.siteWord token.1)) words
          · exact congrArg (max token.1.release) released


private theorem path_cut_at {source : Source} {layout : Layout} {address : Address}
    {valid : (Maps.source source).Valid} {index : Nat}
    {closure : SharedSource.Closure (Maps.source source) index}
    {input : Usize} {release : Nat} {scratch : Scratch}
    (path : SelectedPath source layout address valid closure input release scratch)
    (depth : Nat) (observed : index = min depth (Maps.source source).levels.length) :
    ∃ token : (((Maps.source source).denote valid).take depth).Token,
      SharedSource.tokenWord (((Maps.source source).denote valid).take depth) token =
        closure.cursor.history.flatMap (·.word) ∧
      (((Maps.source source).denote valid).take depth).release token = release ∧
      HEq ((((Maps.source source).denote valid).take depth).final token) closure.snapshot := by
  obtain ⟨token, words, released, final⟩ := SelectedPath.cut_token path
  by_cases short : depth ≤ (Maps.source source).levels.length
  · have same : index = depth := by rw [Nat.min_eq_left short] at observed; exact observed
    subst depth
    exact ⟨token, words, released, final⟩
  · have full : index = (Maps.source source).levels.length := by
      rw [Nat.min_eq_right (by omega)] at observed
      exact observed
    obtain ⟨later, laterWords, laterRelease, laterFinal⟩ := saturated_token
      ((Maps.source source).denote valid) index depth
      (by rw [SharedSource.Source.codeFrom_depth]; exact full)
      (by rw [SharedSource.Source.codeFrom_depth]; omega) token
    exact ⟨later, laterWords.trans words, laterRelease.trans released, laterFinal.trans final⟩


private theorem selected_run_path (source : CheckedSource) (layout : Layout) (address : Address)
    (initial : Scratch) (remaining : Usize) (valid : (Maps.source source.source).Valid)
    (run : Run) (returned : dependent_occurrence_shared.select source layout address initial remaining = ok (.Ok run)) :
    run.source = source ∧ run.requested_cut = address.cut ∧
      run.used_frames.val = min address.cut.val (Maps.source source.source).levels.length ∧
      ∃ index : Nat, ∃ closure : SharedSource.Closure (Maps.source source.source) index, ∃ cursor : Cursor,
        CursorState source.source run.scratch run.used_frames run.used_tags cursor closure ∧
        SelectedPath source.source layout address valid closure cursor.input_cursor cursor.release.val run.scratch ∧
        Cost.Valid ⟨run.work, run.remaining⟩ ∧ run.remaining.val ≤ remaining.val ∧
        run.work.spent.val + run.remaining.val = remaining.val := by
  obtain ⟨result, actual, post⟩ := select_refined source layout address initial remaining valid
  have same : result = .Ok run := Result.ok.inj (actual.symm.trans returned)
  rw [same] at post
  obtain ⟨work, initialized, retained, requested, inner⟩ := post
  obtain ⟨cursor, state, count, scope, stop, endAt⟩ := inner
  obtain ⟨index, closure, represented, path⟩ := state.semantic
  have countValue : run.used_frames.val = min address.cut.val (Maps.source source.source).levels.length := by
    rw [count]
    have mappedLength : (Maps.source source.source).levels.length = source.source.levels.val.length := by
      simp only [Maps.source, List.length_map]
    rw [mappedLength]
    by_cases less : address.cut < alloc.vec.Vec.len source.source.levels
    · rw [if_pos less]
      have bound : address.cut.val ≤ source.source.levels.val.length := by
        scalar_tac
      exact (Nat.min_eq_left bound).symm
    · rw [if_neg less]
      have bound : source.source.levels.val.length ≤ address.cut.val := by
        scalar_tac
      simpa using (Nat.min_eq_right bound).symm
  refine ⟨retained, requested, countValue, index, closure, cursor, represented, path,
    state.meter_valid, state.remaining, ?_⟩
  have zeroSpent : work.spent.val = 0 := by
    rw [dependent_occurrence_shared.empty_work] at initialized
    cases initialized
    rfl
  simpa only [zeroSpent, Nat.zero_add] using state.conserved


private theorem path_view_observes {source : Source} {layout : Layout} {address : Address}
    {valid : (Maps.source source).Valid} (run : Run) {index : Nat}
    {closure : SharedSource.Closure (Maps.source source) index} {input : Usize} {release : Nat}
    (path : SelectedPath source layout address valid closure input release run.scratch)
    (count : run.used_frames.val = index)
    (total : run.used_frames.val = min address.cut.val (Maps.source source).levels.length)
    (cut : Usize) (bound : cut.val ≤ address.cut.val) (viewLayout : Layout) :
    let view : CutView := ⟨run, cut, viewLayout⟩
    (visibleCount view).val = min cut.val (Maps.source source).levels.length ∧
    ∃ earlier : SharedSource.Closure (Maps.source source) (visibleCount view).val,
      ∃ token : (((Maps.source source).denote valid).take cut.val).Token,
      ∃ released : Usize,
        earlier.cursor.history = closure.cursor.history.take (visibleCount view).val ∧
        Evaluation.Prefix source run.scratch (visibleCount view) earlier.snapshot ∧
        SharedSource.tokenWord (((Maps.source source).denote valid).take cut.val) token =
          earlier.cursor.history.flatMap (·.word) ∧
        HEq ((((Maps.source source).denote valid).take cut.val).final token) earlier.snapshot ∧
        dependent_occurrence_shared.release view = ok released ∧
        released.val = (((Maps.source source).denote valid).take cut.val).release token ∧
        ∀ endpoint : Usize, dependent_occurrence_shared.available view endpoint =
          ok (decide ((((Maps.source source).denote valid).take cut.val).release token ≤ endpoint.val)) := by
  dsimp only
  let view : CutView := ⟨run, cut, viewLayout⟩
  have observed : (visibleCount view).val = min cut.val (Maps.source source).levels.length := by
    rw [visibleCount_value]
    change min cut.val run.used_frames.val = _
    rw [total, ← Nat.min_assoc, Nat.min_eq_left bound]
  have earlierBound : (visibleCount view).val ≤ index := by
    rw [visibleCount_value]
    change min cut.val run.used_frames.val ≤ index
    rw [count]
    exact Nat.min_le_right _ _
  obtain ⟨earlier, earlierInput, earlierRelease, earlierPath, history⟩ :=
    path_prefix path (visibleCount view).val earlierBound
  obtain ⟨token, words, released, final⟩ := path_cut_at earlierPath cut.val observed
  obtain ⟨nativeRelease, nativeCall, nativeValue⟩ := path_visible_release earlierPath
  refine ⟨observed, earlier, token, nativeRelease, history,
    path_packets earlierPath (visibleCount view) rfl, words, final, nativeCall,
    nativeValue.trans released.symm, ?_⟩
  intro endpoint
  rw [available_of_release view nativeRelease endpoint nativeCall, nativeValue, released]


/-- Every permitted view of an actual successful selection observes its original
    supplied prefix from the same final scratch. The run's committed total is
    retained separately from the view's saturated observation count. -/
theorem select_supplied_prefixes (source : CheckedSource) (layout : Layout) (address : Address)
    (initial : Scratch) (remaining : Usize) (valid : (Maps.source source.source).Valid)
    (run : Run) (returned : dependent_occurrence_shared.select source layout address initial remaining = ok (.Ok run)) :
    run.source = source ∧ run.requested_cut = address.cut ∧
      run.used_frames.val = min address.cut.val (Maps.source source.source).levels.length ∧
      Cost.Valid ⟨run.work, run.remaining⟩ ∧ run.remaining.val ≤ remaining.val ∧
      run.work.spent.val + run.remaining.val = remaining.val ∧
      ∃ index : Nat, ∃ closure : SharedSource.Closure (Maps.source source.source) index, ∃ cursor : Cursor,
        CursorState source.source run.scratch run.used_frames run.used_tags cursor closure ∧
        ∀ (cut : Usize) (viewLayout : Layout), cut.val ≤ address.cut.val →
          let view : CutView := ⟨run, cut, viewLayout⟩
          dependent_occurrence_shared.view run viewLayout = ok ⟨run, run.requested_cut, viewLayout⟩ ∧
          dependent_occurrence_shared.restrict ⟨run, run.requested_cut, viewLayout⟩ cut = ok (.Ok view) ∧
          dependent_occurrence_shared.retained_source view = ok source ∧
          dependent_occurrence_shared.prefix_seed view = ok source.source.seed ∧
          (visibleCount view).val = min cut.val (Maps.source source.source).levels.length ∧
          ∃ earlier : SharedSource.Closure (Maps.source source.source) (visibleCount view).val,
            ∃ token : (((Maps.source source.source).denote valid).take cut.val).Token,
            ∃ released : Usize,
              earlier.cursor.history = closure.cursor.history.take (visibleCount view).val ∧
              Evaluation.Prefix source.source run.scratch (visibleCount view) earlier.snapshot ∧
              SharedSource.tokenWord (((Maps.source source.source).denote valid).take cut.val) token =
                earlier.cursor.history.flatMap (·.word) ∧
              HEq ((((Maps.source source.source).denote valid).take cut.val).final token) earlier.snapshot ∧
              dependent_occurrence_shared.release view = ok released ∧
              released.val = (((Maps.source source.source).denote valid).take cut.val).release token ∧
              ∀ endpoint : Usize, dependent_occurrence_shared.available view endpoint =
                ok (decide ((((Maps.source source.source).denote valid).take cut.val).release token ≤ endpoint.val)) := by
  obtain ⟨retained, requested, total, index, closure, cursor, state, path, meterValid, bounded, conserved⟩ :=
    selected_run_path source layout address initial remaining valid run returned
  refine ⟨retained, requested, total, meterValid, bounded, conserved, index, closure, cursor, state, ?_⟩
  intro cut viewLayout cutBound
  dsimp only
  refine ⟨view_exact run viewLayout, restrict_exact _ cut (by simpa only [requested] using cutBound),
    ?_, ?_, ?_⟩
  · simpa only [retained] using retained_source_exact (⟨run, cut, viewLayout⟩ : CutView)
  · simpa only [retained] using prefix_seed_exact (⟨run, cut, viewLayout⟩ : CutView)
  · exact path_view_observes run path (state.history.count.symm.trans closure.cursor.length) total cut cutBound viewLayout


/-- Actual view restriction agrees with the existing supplied cut operation on
    every permitted pair of cuts, including zero, saturated cuts and dead tails. -/
theorem select_supplied_restriction (source : CheckedSource) (layout : Layout) (address : Address)
    (initial : Scratch) (remaining : Usize) (valid : (Maps.source source.source).Valid)
    (run : Run) (returned : dependent_occurrence_shared.select source layout address initial remaining = ok (.Ok run))
    (earlier later : Usize) (ordered : earlier.val ≤ later.val)
    (permitted : later.val ≤ address.cut.val) (viewLayout : Layout) :
    let earlyView : CutView := ⟨run, earlier, viewLayout⟩
    let lateView : CutView := ⟨run, later, viewLayout⟩
    ∃ earlyClosure : SharedSource.Closure (Maps.source source.source) (visibleCount earlyView).val,
      ∃ lateClosure : SharedSource.Closure (Maps.source source.source) (visibleCount lateView).val,
      ∃ earlyToken : (((Maps.source source.source).denote valid).take earlier.val).Token,
      ∃ lateToken : (((Maps.source source.source).denote valid).take later.val).Token,
      ∃ earlyRelease lateRelease : Usize,
        dependent_occurrence_shared.restrict lateView earlier = ok (.Ok earlyView) ∧
        ((Maps.source source.source).denote valid).restrictCut earlier.val later.val ordered lateToken = earlyToken ∧
        Evaluation.Prefix source.source run.scratch (visibleCount earlyView) earlyClosure.snapshot ∧
        Evaluation.Prefix source.source run.scratch (visibleCount lateView) lateClosure.snapshot ∧
        HEq ((((Maps.source source.source).denote valid).take earlier.val).final earlyToken) earlyClosure.snapshot ∧
        HEq ((((Maps.source source.source).denote valid).take later.val).final lateToken) lateClosure.snapshot ∧
        dependent_occurrence_shared.release earlyView = ok earlyRelease ∧
        earlyRelease.val = (((Maps.source source.source).denote valid).take earlier.val).release earlyToken ∧
        dependent_occurrence_shared.release lateView = ok lateRelease ∧
        lateRelease.val = (((Maps.source source.source).denote valid).take later.val).release lateToken := by
  obtain ⟨_, _, _, _, _, _, index, closure, cursor, state, observes⟩ :=
    select_supplied_prefixes source layout address initial remaining valid run returned
  obtain ⟨_, _, _, _, _, earlyClosure, earlyToken, earlyRelease, earlyHistory,
      earlyPackets, earlyWords, earlyFinal, earlyCall, earlyValue, _⟩ :=
    observes earlier viewLayout (Nat.le_trans ordered permitted)
  obtain ⟨_, _, _, _, _, lateClosure, lateToken, lateRelease, lateHistory,
      latePackets, lateWords, lateFinal, lateCall, lateValue, _⟩ :=
    observes later viewLayout permitted
  dsimp only
  refine ⟨earlyClosure, lateClosure, earlyToken, lateToken, earlyRelease, lateRelease,
    restrict_exact _ earlier ordered, ?_, earlyPackets, latePackets, earlyFinal, lateFinal,
    earlyCall, earlyValue, lateCall, lateValue⟩
  apply restrict_token_of_prefix ((Maps.source source.source).denote valid)
    earlier.val later.val ordered earlyToken lateToken
  let earlyCount := (visibleCount (⟨run, earlier, viewLayout⟩ : CutView)).val
  let lateCount := (visibleCount (⟨run, later, viewLayout⟩ : CutView)).val
  have counts : earlyCount ≤ lateCount := by
    dsimp only [earlyCount, lateCount]
    rw [visibleCount_value, visibleCount_value]
    change min earlier.val run.used_frames.val ≤ min later.val run.used_frames.val
    omega
  have takeEq : (closure.cursor.history.take lateCount).take earlyCount =
      closure.cursor.history.take earlyCount := by
    rw [List.take_take]
    congr 1
    omega
  refine ⟨((closure.cursor.history.take lateCount).drop earlyCount).flatMap (·.word), ?_⟩
  rw [earlyWords, lateWords, earlyHistory, lateHistory]
  have split := congrArg (fun history : List SharedSource.SiteKey => history.flatMap (·.word))
    (List.take_append_drop earlyCount (closure.cursor.history.take lateCount))
  simpa only [List.flatMap_append, takeEq] using split


private theorem path_frame_final {source : Source} {layout : Layout} {address : Address}
    {valid : (Maps.source source).Valid} {index : Nat} {closure : SharedSource.Closure (Maps.source source) index}
    {input : Usize} {release : Nat} {scratch : Scratch}
    (path : SelectedPath source layout address valid closure input release scratch) (prior : Usize) (bound : prior.val < index) :
    ∃ prefixIndex : Nat, ∃ prefixClosure : SharedSource.Closure (Maps.source source) prefixIndex,
      ∃ prefixInput prefixRelease, ∃ live : prefixIndex < (Maps.source source).levels.length,
      ∃ site : Scheduled.Site (((Maps.source source).levelRecord prefixIndex).actualCode
        (prefixClosure.cursor.callData valid live).menu), ∃ frame : Frame,
      prefixIndex = prior.val ∧ prefixClosure.cursor.history = closure.cursor.history.take prefixIndex ∧
      SelectedPath source layout address valid prefixClosure prefixInput prefixRelease scratch ∧
      dependent_occurrence_shared.frame_at scratch prior = ok (.Ok frame) ∧
      FrameAtSite source valid prefixClosure live site prefixRelease frame := by
  induction path generalizing prior with
  | initial => simp at bound
  | @step stepIndex beforeClosure start oldRelease before after earlier completed position live selected normalize normalized
      finish consumed frame retained observation cells ih =>
      by_cases older : prior.val < stepIndex
      · obtain ⟨prefixIndex, prefixClosure, prefixInput, prefixRelease, prefixLive,
          site, oldFrame, coordinate, history, prefixPath, found, meaning⟩ := ih prior older
        have enough : prefixIndex ≤ beforeClosure.cursor.history.length := by
          rw [beforeClosure.cursor.length]
          omega
        refine ⟨prefixIndex, prefixClosure, prefixInput, prefixRelease, prefixLive,
          site, oldFrame, coordinate, ?_, SelectedPath.preserve prefixPath
            (by intro point; exact cells ⟨point.val, by omega⟩),
          (frame_at_prefix_eq before after prior stepIndex older cells).trans found, meaning⟩
        change prefixClosure.cursor.history =
          (beforeClosure.cursor.history ++ [SharedSource.SiteKey.mk beforeClosure.cursor.plan (SharedSource.siteWord selected)]).take prefixIndex
        rw [take_snoc_before _ _ prefixIndex enough]
        exact history
      · have coordinate : stepIndex = prior.val := by omega
        have native : prior = completed := UScalar.eq_of_val_eq (by omega)
        refine ⟨stepIndex, beforeClosure, start, oldRelease, live, selected, frame,
          coordinate, ?_, SelectedPath.preserve earlier cells, by simpa only [native] using retained, observation⟩
        change beforeClosure.cursor.history =
          (beforeClosure.cursor.history ++ [SharedSource.SiteKey.mk beforeClosure.cursor.plan (SharedSource.siteWord selected)]).take stepIndex
        rw [take_snoc_before _ _ stepIndex (by rw [beforeClosure.cursor.length])]
        have whole : beforeClosure.cursor.history.take beforeClosure.cursor.history.length = beforeClosure.cursor.history := List.take_length
        simpa only [beforeClosure.cursor.length] using whole.symm
  | @preserve sameIndex sameClosure sameInput sameRelease before after earlier cells ih =>
      obtain ⟨prefixIndex, prefixClosure, prefixInput, prefixRelease, live,
        site, frame, coordinate, history, prefixPath, found, meaning⟩ := ih prior bound
      exact ⟨prefixIndex, prefixClosure, prefixInput, prefixRelease, live, site, frame,
        coordinate, history, SelectedPath.preserve prefixPath
          (by intro point; exact cells ⟨point.val, by omega⟩),
        (frame_at_prefix_eq before after prior sameIndex bound cells).trans found, meaning⟩


/-- Every visible generated frame retains its own actual source site, incoming
    and next plans, accumulated release and whole-prefix packet interpretation. -/
theorem select_supplied_frame (source : CheckedSource) (layout : Layout) (address : Address)
    (initial : Scratch) (remaining : Usize) (valid : (Maps.source source.source).Valid)
    (run : Run) (returned : dependent_occurrence_shared.select source layout address initial remaining = ok (.Ok run))
    (cut : Usize) (permitted : cut.val ≤ address.cut.val) (viewLayout : Layout)
    (prior : Usize) (visible : prior.val < (visibleCount (⟨run, cut, viewLayout⟩ : CutView)).val) :
    run.source = source ∧
      dependent_occurrence_shared.restrict ⟨run, run.requested_cut, viewLayout⟩ cut =
        ok (.Ok ⟨run, cut, viewLayout⟩) ∧
      ∃ closure : SharedSource.Closure (Maps.source source.source) prior.val,
        ∃ release : Nat, ∃ live : prior.val < (Maps.source source.source).levels.length,
        ∃ site : Scheduled.Site (((Maps.source source.source).levelRecord prior.val).actualCode
          (closure.cursor.callData valid live).menu), ∃ frame : Frame,
        ∃ token : (((Maps.source source.source).denote valid).take prior.val).Token,
          dependent_occurrence_shared.frame ⟨run, cut, viewLayout⟩ prior = ok (some frame) ∧
          Evaluation.Prefix source.source run.scratch prior closure.snapshot ∧
          SharedSource.tokenWord (((Maps.source source.source).denote valid).take prior.val) token =
            closure.cursor.history.flatMap (·.word) ∧
          (((Maps.source source.source).denote valid).take prior.val).release token = release ∧
          HEq ((((Maps.source source.source).denote valid).take prior.val).final token) closure.snapshot ∧
          frame.incoming.plan.val = closure.cursor.plan ∧ frame.incoming.capture_end.val = prior.val ∧
          frame.next.plan.val = (closure.cursor.advance valid live site).plan ∧ frame.next.capture_end.val = prior.val + 1 ∧
          frame.accumulated_release.val = max release site.release ∧
          frame.emit_slot.val = ((((Maps.source source.source).levelRecord prior.val).actualShape
            (closure.cursor.callData valid live).menu).slot site).val ∧
          Maps.packet frame.packet = some ⟨((Maps.source source.source).levelRecord prior.val).declaration.family,
            Scheduled.evalSite (((Maps.source source.source).levelRecord prior.val).actualFormed
              (valid.levels prior.val _ ((Maps.source source.source).levelRecord_lookup prior.val live))
              (closure.cursor.callData valid live).menu) closure.snapshot.env () site⟩ := by
  obtain ⟨retained, requested, _, index, closure, cursor, state, path, _, _, _⟩ :=
    selected_run_path source layout address initial remaining valid run returned
  have count : run.used_frames.val = index := state.history.count.symm.trans closure.cursor.length
  have inside : prior.val < index := by
    rw [visibleCount_value] at visible
    change prior.val < min cut.val run.used_frames.val at visible
    omega
  obtain ⟨prefixIndex, prefixClosure, prefixInput, prefixRelease, live, site, frame,
      coordinate, history, prefixPath, found, observation⟩ := path_frame_final path prior inside
  subst prefixIndex
  obtain ⟨token, words, released, final⟩ := SelectedPath.cut_token prefixPath
  refine ⟨retained, restrict_exact _ cut (by simpa only [requested] using permitted), prefixClosure, prefixRelease, live, site, frame, token,
    view_frame_from_raw _ prior frame visible found,
    path_packets prefixPath prior rfl, words, released, final, observation⟩


/-- The two actual layout views of a selected run are related by the existing
    supplied head transport, preserving whole packets and all cut restrictions. -/
theorem select_supplied_head_transport (source : CheckedSource) (layout : Layout) (address : Address)
    (initial : Scratch) (remaining : Usize) (valid : (Maps.source source.source).Valid)
    (run : Run) (returned : dependent_occurrence_shared.select source layout address initial remaining = ok (.Ok run))
    (cut : Usize) (permitted : cut.val ≤ address.cut.val) :
    let original : CutView := ⟨run, cut, .Source⟩
    let changed : CutView := ⟨run, cut, .ReassociatedHead⟩
    let supplied := (Maps.source source.source).denote valid
    let moved := SharedSource.reassociateSupplied supplied
    let action := SharedSource.reassociateTransport supplied
    dependent_occurrence_shared.transport original = ok changed ∧
    dependent_occurrence_shared.transport changed = ok original ∧
    ∃ closure : SharedSource.Closure (Maps.source source.source) (visibleCount original).val,
      ∃ token : (supplied.take cut.val).Token,
      ∃ target : (moved.take cut.val).Token, ∃ released : Usize,
        target = action.cutEquiv cut.val token ∧ (action.cutEquiv cut.val).symm target = token ∧
        Evaluation.Prefix source.source run.scratch (visibleCount original) closure.snapshot ∧
        HEq ((supplied.take cut.val).final token) closure.snapshot ∧
        HEq ((moved.take cut.val).final target) closure.snapshot ∧
        dependent_occurrence_shared.release original = ok released ∧
        dependent_occurrence_shared.release changed = ok released ∧
        released.val = (supplied.take cut.val).release token ∧
        released.val = (moved.take cut.val).release target ∧
        (∀ first : Nat, ∀ bound : first ≤ cut.val,
          moved.restrictCut first cut.val bound target =
            action.cutEquiv first (supplied.restrictCut first cut.val bound token)) ∧
        (∀ endpoint : Nat, ((supplied.take cut.val).bank.query endpoint).map (action.cutEquiv cut.val) =
          (moved.take cut.val).bank.query endpoint) := by
  obtain ⟨_, _, _, _, _, _, index, full, cursor, state, observes⟩ :=
    select_supplied_prefixes source layout address initial remaining valid run returned
  obtain ⟨_, _, _, _, _, closure, token, released, _, packets, _, final, releaseCall, releaseValue, _⟩ :=
    observes cut .Source permitted
  dsimp only
  let supplied := (Maps.source source.source).denote valid
  let action := SharedSource.reassociateTransport supplied
  let target := action.cutEquiv cut.val token
  refine ⟨rfl, rfl, closure, token, target, released, rfl,
    (action.cutEquiv cut.val).symm_apply_apply token, packets, final, ?_,
    releaseCall, releaseCall, releaseValue, ?_, ?_, ?_⟩
  · exact (heq_of_eq (action.cut_final cut.val token)).trans final
  · exact releaseValue.trans (action.cut_release cut.val token).symm
  · intro first bound
    exact action.naturality bound token
  · intro endpoint
    exact SharedSource.reassociate_cut_query supplied cut.val endpoint




theorem encode_push_capacity (buffer : alloc.vec.Vec Tag) (used remaining : Usize) (tag : Tag)
    (full : buffer.val.length ≤ used.val) :
    dependent_occurrence_shared.encode_push buffer used remaining tag =
      ok (.Err .Capacity, buffer, used, remaining) := by
  simp [dependent_occurrence_shared.encode_push,
    show used >= alloc.vec.Vec.len buffer by scalar_tac]

theorem encode_push_resource (buffer : alloc.vec.Vec Tag) (used : Usize) (tag : Tag)
    (room : used.val < buffer.val.length) :
    dependent_occurrence_shared.encode_push buffer used 0#usize tag =
      ok (.Err .Resource, buffer, used, 0#usize) := by
  simp [dependent_occurrence_shared.encode_push,
    show ¬ used >= alloc.vec.Vec.len buffer by scalar_tac]

theorem encode_push_success (buffer : alloc.vec.Vec Tag) (used remaining : Usize) (tag : Tag)
    (room : used.val < buffer.val.length) (funded : 0 < remaining.val) :
    ∃ next rest, dependent_occurrence_shared.encode_push buffer used remaining tag =
        ok (.Ok (), buffer.set used tag, next, rest) ∧
      next.val = used.val + 1 ∧ rest.val + 1 = remaining.val := by
  obtain ⟨rest, decreased, restValue⟩ := spec_imp_exists
    (Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
  obtain ⟨next, increased, nextValue⟩ := spec_imp_exists
    (Usize.add_spec (x := used) (y := 1#usize) (by have := buffer.property; scalar_tac))
  obtain ⟨⟨prior, back⟩, indexed, _, effect⟩ := spec_imp_exists
    (alloc.vec.Vec.index_mut_usize_spec buffer used room)
  have actualIndex : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Tag) buffer used =
      ok (prior, back) := by
    exact indexed
  refine ⟨next, rest, ?_, by scalar_tac, by have := restValue.1; scalar_tac⟩
  simp [dependent_occurrence_shared.encode_push,
    show ¬ used >= alloc.vec.Vec.len buffer by scalar_tac,
    show remaining ≠ 0#usize by scalar_tac, decreased, increased, actualIndex, effect]

private structure EncodingState (initial : alloc.vec.Vec Tag) (first allowance : Usize)
    (written : List Tag) (buffer : alloc.vec.Vec Tag) (used remaining : Usize) : Prop where
  capacity : buffer.val.length = initial.val.length
  bounded : used.val ≤ buffer.val.length
  position : used.val = first.val + written.length
  charge : remaining.val + written.length = allowance.val
  contents : buffer.val.take used.val = initial.val.take first.val ++ written
  tail : ∀ index : Nat, used.val ≤ index → buffer.val[index]? = initial.val[index]?

private theorem EncodingState.initial (buffer : alloc.vec.Vec Tag) (used remaining : Usize)
    (bounded : used.val ≤ buffer.val.length) : EncodingState buffer used remaining [] buffer used remaining :=
  ⟨rfl, bounded, by simp, by simp, by simp, by intro _ _; rfl⟩

private theorem EncodingState.push {initial buffer : alloc.vec.Vec Tag} {first allowance used remaining next rest : Usize}
    {written : List Tag} (state : EncodingState initial first allowance written buffer used remaining)
    (tag : Tag) (room : used.val < buffer.val.length)
    (advanced : next.val = used.val + 1) (decreased : rest.val + 1 = remaining.val) :
    EncodingState initial first allowance (written ++ [tag]) (buffer.set used tag) next rest := by
  refine ⟨by simpa [alloc.vec.Vec.set] using state.capacity,
    by simpa [alloc.vec.Vec.set] using (show next.val ≤ buffer.val.length by omega),
    by simp only [List.length_append, List.length_singleton]; have := state.position; omega,
    by simp only [List.length_append, List.length_singleton]; have := state.charge; omega, ?_, ?_⟩
  · change (buffer.val.set used.val tag).take next.val = _
    rw [advanced, List.take_add_one]
    have oldPrefix : (buffer.val.set used.val tag).take used.val = buffer.val.take used.val := by
      rw [List.take_set]
      simp [List.set_eq_of_length_le, List.length_take]
    rw [oldPrefix, state.contents]
    simp [room, List.append_assoc]
  · intro index later
    have different : used.val ≠ index := by omega
    simpa [alloc.vec.Vec.set, different] using state.tail index (by omega)

private def EncodingResult (initial : alloc.vec.Vec Tag) (first allowance : Usize) (target : List Tag)
    (result : core.result.Result Unit OccSharedError) (buffer : alloc.vec.Vec Tag) (used remaining : Usize) : Prop :=
  ∃ written pending : List Tag, target = written ++ pending ∧
    EncodingState initial first allowance written buffer used remaining ∧
    ((result = .Ok () ∧ pending = []) ∨
      ∃ error, result = .Err error ∧ pending ≠ [] ∧
        ((error = .Capacity ∧ used.val = buffer.val.length) ∨
          (error = .Resource ∧ remaining.val = 0 ∧ used.val < buffer.val.length)))

private theorem EncodingState.refused {initial buffer : alloc.vec.Vec Tag} {first allowance used remaining : Usize}
    {written : List Tag} (state : EncodingState initial first allowance written buffer used remaining)
    (pending : List Tag) (nonempty : pending ≠ []) (error : OccSharedError)
    (reason : (error = .Capacity ∧ used.val = buffer.val.length) ∨
      (error = .Resource ∧ remaining.val = 0 ∧ used.val < buffer.val.length)) :
    EncodingResult initial first allowance (written ++ pending) (.Err error) buffer used remaining :=
  ⟨written, pending, rfl, state, Or.inr ⟨error, rfl, nonempty, reason⟩⟩

private theorem EncodingState.complete {initial buffer : alloc.vec.Vec Tag} {first allowance used remaining : Usize}
    {written : List Tag} (state : EncodingState initial first allowance written buffer used remaining) :
    EncodingResult initial first allowance written (.Ok ()) buffer used remaining :=
  ⟨written, [], by simp, state, Or.inl ⟨rfl, rfl⟩⟩

private theorem encoding_plain_loop {scratch : Scratch} (end1 index : Usize) (word : List SiteTag)
    (stored : StoredWord scratch index end1 word)
    {initial buffer : alloc.vec.Vec Tag} {first allowance used remaining : Usize} {written : List Tag}
    (state : EncodingState initial first allowance written buffer used remaining) :
    ∃ result after next rest,
      dependent_occurrence_shared.encode_inner_loop0 scratch end1 buffer used remaining index =
        ok (result, after, next, rest) ∧
      EncodingResult initial first allowance (written ++ word.map Tag.Site ++ [.Stop]) result after next rest := by
  induction word generalizing index buffer used remaining written with
  | nil =>
    have ended : index >= end1 := by have := stored.length; scalar_tac
    by_cases room : used.val < buffer.val.length
    · by_cases funded : 0 < remaining.val
      · obtain ⟨next, rest, pushed, advanced, decreased⟩ := encode_push_success buffer used remaining .Stop room funded
        refine ⟨.Ok (), buffer.set used .Stop, next, rest, ?_, ?_⟩
        · rw [dependent_occurrence_shared.encode_inner_loop0, loop]
          simp [dependent_occurrence_shared.encode_inner_loop0.body, ended, pushed]
        simpa using (state.push .Stop room advanced decreased).complete
      · have zero : remaining = 0#usize := by scalar_tac
        refine ⟨.Err .Resource, buffer, used, remaining, ?_, ?_⟩
        · rw [dependent_occurrence_shared.encode_inner_loop0, loop]
          simp [dependent_occurrence_shared.encode_inner_loop0.body, ended, zero,
            encode_push_resource buffer used .Stop room]
        · simpa using state.refused [.Stop] (by simp) .Resource (Or.inr ⟨rfl, by scalar_tac, room⟩)
    · refine ⟨.Err .Capacity, buffer, used, remaining, ?_, ?_⟩
      · rw [dependent_occurrence_shared.encode_inner_loop0, loop]
        simp [dependent_occurrence_shared.encode_inner_loop0.body, ended,
          encode_push_capacity buffer used remaining .Stop (by omega)]
      simpa using state.refused [.Stop] (by simp) .Capacity (Or.inl ⟨rfl, by have := state.bounded; omega⟩)
  | cons head tail ih =>
    have length : end1.val = index.val + (head :: tail).length := stored.length
    have inside : ¬ index >= end1 := by scalar_tac
    have read : dependent_occurrence_shared.tag_at scratch index = ok (.Ok head) := by
      rw [Evaluation.tag_at_exact]
      have lookup := stored.lookup ⟨0, by simp⟩
      have cell : scratch.tags.val[index.val]? = some ⟨some head⟩ := by simpa using lookup
      simp [cell]
    by_cases room : used.val < buffer.val.length
    · by_cases funded : 0 < remaining.val
      · obtain ⟨next, rest, pushed, advanced, decreased⟩ := encode_push_success buffer used remaining (.Site head) room funded
        obtain ⟨nextIndex, increment, coordinate⟩ := spec_imp_exists
          (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have location : nextIndex.val = index.val + 1 := by scalar_tac
        have suffix : StoredWord scratch nextIndex end1 tail := by
          refine ⟨by simp only [List.length_cons] at length; omega, stored.bounded, ?_⟩
          intro point
          have cell := stored.lookup ⟨point.val + 1, by simp⟩
          simpa [location, Nat.add_assoc, Nat.add_comm 1 point.val] using cell
        obtain ⟨result, after, finish, final, copied, meaning⟩ :=
          ih nextIndex suffix (state.push (.Site head) room advanced decreased)
        refine ⟨result, after, finish, final, ?_, ?_⟩
        · rw [dependent_occurrence_shared.encode_inner_loop0, loop]
          simp [dependent_occurrence_shared.encode_inner_loop0.body, inside, read, pushed, increment,
            core.result.Result.Insts.CoreOpsTry.branch]
          exact copied
        · simpa [List.map_cons, List.append_assoc] using meaning
      · have zero : remaining = 0#usize := by scalar_tac
        refine ⟨.Err .Resource, buffer, used, remaining, ?_, ?_⟩
        · rw [dependent_occurrence_shared.encode_inner_loop0, loop]
          simp [dependent_occurrence_shared.encode_inner_loop0.body, inside, read, zero,
            encode_push_resource buffer used (.Site head) room, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        · simpa only [List.append_assoc] using
            state.refused ((head :: tail).map Tag.Site ++ [.Stop]) (by simp) .Resource
              (Or.inr ⟨rfl, by scalar_tac, room⟩)
    · refine ⟨.Err .Capacity, buffer, used, remaining, ?_, ?_⟩
      · rw [dependent_occurrence_shared.encode_inner_loop0, loop]
        simp [dependent_occurrence_shared.encode_inner_loop0.body, inside, read,
          encode_push_capacity buffer used remaining (.Site head) (by omega), core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      · simpa only [List.append_assoc] using
          state.refused ((head :: tail).map Tag.Site ++ [.Stop]) (by simp) .Capacity
            (Or.inl ⟨rfl, by have := state.bounded; omega⟩)


private theorem encode_loop1_eq : dependent_occurrence_shared.encode_inner_loop1 =
    dependent_occurrence_shared.encode_inner_loop0 := rfl
private theorem encode_loop2_eq : dependent_occurrence_shared.encode_inner_loop2 =
    dependent_occurrence_shared.encode_inner_loop0 := rfl
private theorem encode_loop3_eq : dependent_occurrence_shared.encode_inner_loop3 =
    dependent_occurrence_shared.encode_inner_loop0 := rfl
private theorem encode_loop4_eq : dependent_occurrence_shared.encode_inner_loop4 =
    dependent_occurrence_shared.encode_inner_loop0 := rfl

private theorem encoding_stored_at {scratch : Scratch} {first past : Usize} {word : List SiteTag}
    (stored : StoredWord scratch first past word) (point : Fin word.length) (coordinate : Usize)
    (located : coordinate.val = first.val + point.val) :
    dependent_occurrence_shared.tag_at scratch coordinate = ok (.Ok (word.get point)) := by
  rw [Evaluation.tag_at_exact]
  simp [located, stored.lookup point]

private theorem encoding_suffix {scratch : Scratch} {past : Usize} {head tail : List SiteTag}
    (stored : StoredWord scratch 0#usize past (head ++ tail)) (start : Usize)
    (located : start.val = head.length) : StoredWord scratch start past tail := by
  have length : past.val = head.length + tail.length := by
    simpa using stored.length
  refine ⟨by omega, stored.bounded, ?_⟩
  intro point
  have cell := stored.lookup ⟨head.length + point.val, by simp⟩
  simpa [located] using cell

private theorem EncodingState.write_once {initial buffer : alloc.vec.Vec Tag}
    {first allowance used remaining : Usize} {written : List Tag}
    (state : EncodingState initial first allowance written buffer used remaining) (tag : Tag) (pending : List Tag) :
    ∃ result after next rest, dependent_occurrence_shared.encode_push buffer used remaining tag =
        ok (result, after, next, rest) ∧
      ((result = .Ok () ∧ EncodingState initial first allowance (written ++ [tag]) after next rest) ∨
        ∃ error, result = .Err error ∧ EncodingResult initial first allowance (written ++ tag :: pending)
          (.Err error) after next rest) := by
  by_cases room : used.val < buffer.val.length
  · by_cases funded : 0 < remaining.val
    · obtain ⟨next, rest, pushed, advanced, decreased⟩ := encode_push_success buffer used remaining tag room funded
      exact ⟨.Ok (), buffer.set used tag, next, rest, pushed,
        Or.inl ⟨rfl, state.push tag room advanced decreased⟩⟩
    · have zero : remaining = 0#usize := by scalar_tac
      refine ⟨.Err .Resource, buffer, used, remaining, ?_, Or.inr ⟨.Resource, rfl, ?_⟩⟩
      · simpa only [zero] using encode_push_resource buffer used tag room
      · exact state.refused _ (by simp) .Resource (Or.inr ⟨rfl, by scalar_tac, room⟩)
  · exact ⟨.Err .Capacity, buffer, used, remaining,
      encode_push_capacity buffer used remaining tag (by omega),
      Or.inr ⟨.Capacity, rfl, state.refused _ (by simp) .Capacity
        (Or.inl ⟨rfl, by have := state.bounded; omega⟩)⟩⟩

private theorem encoding_inner_source {scratch : Scratch} (end1 : Usize) (word : List SiteTag)
    (stored : StoredWord scratch 0#usize end1 word)
    {initial buffer : alloc.vec.Vec Tag} {first allowance used remaining : Usize} {written : List Tag}
    (state : EncodingState initial first allowance written buffer used remaining) :
    ∃ result after next rest,
      dependent_occurrence_shared.encode_inner scratch end1 .Source buffer used remaining =
        ok (result, after, next, rest) ∧
      EncodingResult initial first allowance (written ++ word.map Tag.Site ++ [.Stop]) result after next rest := by
  obtain ⟨result, after, next, rest, actual, checked⟩ := encoding_plain_loop end1 0#usize word stored state
  refine ⟨result, after, next, rest, ?_, checked⟩
  by_cases positive : end1 > 0#usize <;>
    simpa [dependent_occurrence_shared.encode_inner, dependent_occurrence_shared.is_reassociated,
      positive, encode_loop3_eq, encode_loop4_eq] using actual

private theorem encoding_inner_empty {scratch : Scratch} (end1 : Usize)
    (stored : StoredWord scratch 0#usize end1 []) (layout : Layout)
    {initial buffer : alloc.vec.Vec Tag} {first allowance used remaining : Usize} {written : List Tag}
    (state : EncodingState initial first allowance written buffer used remaining) :
    ∃ result after next rest,
      dependent_occurrence_shared.encode_inner scratch end1 layout buffer used remaining =
        ok (result, after, next, rest) ∧
      EncodingResult initial first allowance (written ++ [.Stop]) result after next rest := by
  obtain ⟨result, after, next, rest, actual, checked⟩ := encoding_plain_loop end1 0#usize [] stored state
  have zero : end1 = 0#usize := UScalar.eq_of_val_eq (by simpa using stored.length)
  refine ⟨result, after, next, rest, ?_, by simpa using checked⟩
  simpa [dependent_occurrence_shared.encode_inner, zero, encode_loop4_eq] using actual

private theorem encoding_inner_left {scratch : Scratch} (end1 : Usize) (tail : List SiteTag)
    (stored : StoredWord scratch 0#usize end1 (.Left :: .Left :: tail))
    {initial buffer : alloc.vec.Vec Tag} {first allowance used remaining : Usize} {written : List Tag}
    (state : EncodingState initial first allowance written buffer used remaining) :
    ∃ result after next rest,
      dependent_occurrence_shared.encode_inner scratch end1 .ReassociatedHead buffer used remaining =
        ok (result, after, next, rest) ∧
      EncodingResult initial first allowance (written ++ (.Left :: tail).map Tag.Site ++ [.Stop]) result after next rest := by
  have positive : end1 > 0#usize := by have := stored.length; scalar_tac
  have firstRead := encoding_stored_at stored ⟨0, by simp⟩ 0#usize (by simp)
  have secondRead := encoding_stored_at stored ⟨1, by simp⟩ 1#usize (by simp)
  simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at firstRead secondRead
  obtain ⟨result, after, next, rest, pushed, meaning⟩ :=
    state.write_once (.Site .Left) (tail.map Tag.Site ++ [.Stop])
  rcases meaning with ⟨accepted, nextState⟩ | ⟨error, refused, prefixResult⟩
  · rw [accepted] at pushed
    have suffix := encoding_suffix (head := [.Left, .Left]) stored 2#usize (by simp)
    obtain ⟨finalResult, finalBuffer, finalUsed, finalRemaining, copied, checked⟩ :=
      encoding_plain_loop end1 2#usize tail suffix nextState
    refine ⟨finalResult, finalBuffer, finalUsed, finalRemaining, ?_, ?_⟩
    · simp [dependent_occurrence_shared.encode_inner, positive, dependent_occurrence_shared.is_reassociated,
        firstRead, secondRead, pushed, copied, core.result.Result.Insts.CoreOpsTry.branch]
    · simpa [List.append_assoc] using checked
  · rw [refused] at pushed
    refine ⟨.Err error, after, next, rest, ?_, ?_⟩
    · simp [dependent_occurrence_shared.encode_inner, positive, dependent_occurrence_shared.is_reassociated,
        firstRead, secondRead, pushed, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · simpa [List.append_assoc] using prefixResult


private theorem encoding_inner_middle {scratch : Scratch} (end1 : Usize) (tail : List SiteTag)
    (stored : StoredWord scratch 0#usize end1 (.Left :: .Right :: tail))
    {initial buffer : alloc.vec.Vec Tag} {first allowance used remaining : Usize} {written : List Tag}
    (state : EncodingState initial first allowance written buffer used remaining) :
    ∃ result after next rest,
      dependent_occurrence_shared.encode_inner scratch end1 .ReassociatedHead buffer used remaining =
        ok (result, after, next, rest) ∧
      EncodingResult initial first allowance (written ++ (.Right :: .Left :: tail).map Tag.Site ++ [.Stop]) result after next rest := by
  have positive : end1 > 0#usize := by have := stored.length; scalar_tac
  have firstRead := encoding_stored_at stored ⟨0, by simp⟩ 0#usize (by simp)
  have secondRead := encoding_stored_at stored ⟨1, by simp⟩ 1#usize (by simp)
  simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at firstRead secondRead
  obtain ⟨result, after, next, rest, pushed, meaning⟩ :=
    state.write_once (.Site .Right) (.Site .Left :: tail.map Tag.Site ++ [.Stop])
  rcases meaning with ⟨accepted, nextState⟩ | ⟨error, refused, prefixResult⟩
  · rw [accepted] at pushed
    obtain ⟨secondResult, secondBuffer, secondUsed, secondRemaining, secondPush, secondMeaning⟩ :=
      nextState.write_once (.Site .Left) (tail.map Tag.Site ++ [.Stop])
    rcases secondMeaning with ⟨secondAccepted, secondState⟩ | ⟨error, secondRefused, secondPrefix⟩
    · rw [secondAccepted] at secondPush
      have suffix := encoding_suffix (head := [.Left, .Right]) stored 2#usize (by simp)
      obtain ⟨finalResult, finalBuffer, finalUsed, finalRemaining, copied, checked⟩ :=
        encoding_plain_loop end1 2#usize tail suffix secondState
      refine ⟨finalResult, finalBuffer, finalUsed, finalRemaining, ?_, ?_⟩
      · simp [dependent_occurrence_shared.encode_inner, positive, dependent_occurrence_shared.is_reassociated,
          firstRead, secondRead, pushed, secondPush, encode_loop1_eq, copied, core.result.Result.Insts.CoreOpsTry.branch]
      · simpa [List.append_assoc] using checked
    · rw [secondRefused] at secondPush
      refine ⟨.Err error, secondBuffer, secondUsed, secondRemaining, ?_, ?_⟩
      · simp [dependent_occurrence_shared.encode_inner, positive, dependent_occurrence_shared.is_reassociated,
          firstRead, secondRead, pushed, secondPush, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      · simpa [List.append_assoc] using secondPrefix
  · rw [refused] at pushed
    refine ⟨.Err error, after, next, rest, ?_, ?_⟩
    · simp [dependent_occurrence_shared.encode_inner, positive, dependent_occurrence_shared.is_reassociated,
        firstRead, secondRead, pushed, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · simpa [List.append_assoc] using prefixResult

private theorem encoding_inner_right {scratch : Scratch} (end1 : Usize) (tail : List SiteTag)
    (stored : StoredWord scratch 0#usize end1 (.Right :: tail))
    {initial buffer : alloc.vec.Vec Tag} {first allowance used remaining : Usize} {written : List Tag}
    (state : EncodingState initial first allowance written buffer used remaining) :
    ∃ result after next rest,
      dependent_occurrence_shared.encode_inner scratch end1 .ReassociatedHead buffer used remaining =
        ok (result, after, next, rest) ∧
      EncodingResult initial first allowance (written ++ (.Right :: .Right :: tail).map Tag.Site ++ [.Stop]) result after next rest := by
  have positive : end1 > 0#usize := by have := stored.length; scalar_tac
  have firstRead := encoding_stored_at stored ⟨0, by simp⟩ 0#usize (by simp)
  simp only [List.get_eq_getElem, List.getElem_cons_zero] at firstRead
  obtain ⟨result, after, next, rest, pushed, meaning⟩ :=
    state.write_once (.Site .Right) (.Site .Right :: tail.map Tag.Site ++ [.Stop])
  rcases meaning with ⟨accepted, nextState⟩ | ⟨error, refused, prefixResult⟩
  · rw [accepted] at pushed
    obtain ⟨secondResult, secondBuffer, secondUsed, secondRemaining, secondPush, secondMeaning⟩ :=
      nextState.write_once (.Site .Right) (tail.map Tag.Site ++ [.Stop])
    rcases secondMeaning with ⟨secondAccepted, secondState⟩ | ⟨error, secondRefused, secondPrefix⟩
    · rw [secondAccepted] at secondPush
      have suffix := encoding_suffix (head := [.Right]) stored 1#usize (by simp)
      obtain ⟨finalResult, finalBuffer, finalUsed, finalRemaining, copied, checked⟩ :=
        encoding_plain_loop end1 1#usize tail suffix secondState
      refine ⟨finalResult, finalBuffer, finalUsed, finalRemaining, ?_, ?_⟩
      · simp [dependent_occurrence_shared.encode_inner, positive, dependent_occurrence_shared.is_reassociated,
          firstRead, pushed, secondPush, encode_loop2_eq, copied, core.result.Result.Insts.CoreOpsTry.branch]
      · simpa [List.append_assoc] using checked
    · rw [secondRefused] at secondPush
      refine ⟨.Err error, secondBuffer, secondUsed, secondRemaining, ?_, ?_⟩
      · simp [dependent_occurrence_shared.encode_inner, positive, dependent_occurrence_shared.is_reassociated,
          firstRead, pushed, secondPush, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      · simpa [List.append_assoc] using secondPrefix
  · rw [refused] at pushed
    refine ⟨.Err error, after, next, rest, ?_, ?_⟩
    · simp [dependent_occurrence_shared.encode_inner, positive, dependent_occurrence_shared.is_reassociated,
        firstRead, pushed, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · simpa [List.append_assoc] using prefixResult


def encodingTag : Tag → SharedSource.Tag
  | .Site tag => .site (Maps.siteTag tag)
  | .Stop => .stop

/-- An encoding budget charges emitted tags only. Input slots are already
    initialized; refusals retain the exact written prefix and untouched tail. -/
def EncodingPost (view : CutView) (initial : alloc.vec.Vec Tag) (allowance : Usize)
    (target : List SharedSource.Tag) (output : core.result.Result Encoding EncodingRefusal) : Prop :=
  match output with
  | .Ok encoded =>
      encoded.address.scope = view.run.source.source.scope ∧ encoded.address.cut = view.requested_cut ∧
      encoded.written.val = encoded.address.tags.val.length ∧ encoded.written.val = target.length ∧
      encoded.written.val ≤ initial.val.length ∧ encoded.remaining.val + encoded.written.val = allowance.val ∧
      encoded.address.tags.val.map encodingTag = target
  | .Err refusal =>
      refusal.buffer.val.length = initial.val.length ∧ refusal.written.val ≤ initial.val.length ∧
      refusal.written.val < target.length ∧ refusal.remaining.val + refusal.written.val = allowance.val ∧
      (refusal.buffer.val.take refusal.written.val).map encodingTag = target.take refusal.written.val ∧
      (∀ index : Nat, refusal.written.val ≤ index → refusal.buffer.val[index]? = initial.val[index]?) ∧
      ((refusal.error = .Capacity ∧ refusal.written.val = initial.val.length) ∨
        (refusal.error = .Resource ∧ refusal.remaining.val = 0 ∧ refusal.written.val < initial.val.length))

private theorem encoding_package (view : CutView) (buffer : alloc.vec.Vec Tag) (allowance end1 : Usize)
    (target : List Tag) (ended : dependent_occurrence_shared.encoding_end view = ok (.Ok end1))
    (result : core.result.Result Unit OccSharedError) (after : alloc.vec.Vec Tag) (used remaining : Usize)
    (actual : dependent_occurrence_shared.encode_inner view.run.scratch end1 view.layout buffer 0#usize allowance =
      ok (result, after, used, remaining))
    (meaning : EncodingResult buffer 0#usize allowance target result after used remaining) :
    ∃ output, dependent_occurrence_shared.encode view buffer allowance = ok output ∧
      EncodingPost view buffer allowance (target.map encodingTag) output := by
  obtain ⟨written, pending, split, state, outcome⟩ := meaning
  have position : used.val = written.length := by simpa using state.position
  have contents : after.val.take used.val = written := by simpa using state.contents
  rcases outcome with ⟨accepted, complete⟩ | ⟨error, refused, nonempty, reason⟩
  · rw [complete, List.append_nil] at split
    subst target
    rw [accepted] at actual
    obtain ⟨shortened, resized, value⟩ := spec_imp_exists
      (alloc.vec.Vec.resize_spec Tag.Insts.CoreCloneClone after used .Stop rfl)
    have truncated : shortened.val = written := by
      rw [value]
      simpa [List.resize, Nat.sub_eq_zero_of_le state.bounded] using contents
    let encoded : Encoding := ⟨⟨view.run.source.source.scope, view.requested_cut, shortened⟩, used, remaining⟩
    refine ⟨.Ok encoded, ?_, ?_⟩
    · simp [dependent_occurrence_shared.encode, ended, actual, resized, encoded]
    · dsimp only [EncodingPost, encoded]
      exact ⟨rfl, rfl, by simpa [truncated] using position, by simpa using position,
        by have := state.bounded; have := state.capacity; omega, by simpa [position] using state.charge,
        by simp [truncated]⟩
  · rw [refused] at actual
    let refusal : EncodingRefusal := ⟨error, after, used, remaining⟩
    refine ⟨.Err refusal, ?_, ?_⟩
    · simp [dependent_occurrence_shared.encode, ended, actual, refusal]
    · dsimp only [EncodingPost, refusal]
      have pendingPositive : 0 < pending.length := List.length_pos_iff.mpr nonempty
      refine ⟨state.capacity, by have := state.bounded; have := state.capacity; omega, ?_,
        by simpa [position] using state.charge, ?_, state.tail, ?_⟩
      · rw [List.length_map, split, List.length_append]
        omega
      · rw [contents, ← List.map_take, split, position, List.take_left]
      · simpa only [state.capacity] using reason






private theorem stored_append {scratch : Scratch} {first middle past : Usize} {left right : List SiteTag}
    (priorWord : StoredWord scratch first middle left) (suffix : StoredWord scratch middle past right) :
    StoredWord scratch first past (left ++ right) := by
  refine ⟨by have := priorWord.length; have := suffix.length; simp only [List.length_append]; omega,
    suffix.bounded, ?_⟩
  intro point
  by_cases before : point.val < left.length
  · simpa [List.get_eq_getElem, before] using priorWord.lookup ⟨point.val, before⟩
  · have localBound : point.val - left.length < right.length := by have := point.isLt; simp at this; omega
    have cell := suffix.lookup ⟨point.val - left.length, localBound⟩
    have coordinate : middle.val + (point.val - left.length) = first.val + point.val := by
      have := priorWord.length
      omega
    have selected : (left ++ right).get point = right.get ⟨point.val - left.length, localBound⟩ := by
      simp only [List.get_eq_getElem]
      rw [List.getElem_append_right (by omega)]
    simpa only [coordinate, selected] using cell

private theorem stored_same_cells {before after : Scratch} {past : Usize} {word : List SiteTag}
    (stored : StoredWord before 0#usize past word)
    (capacity : after.tags.val.length = before.tags.val.length)
    (cells : ∀ point : Fin past.val, after.tags.val[point.val]? = before.tags.val[point.val]?) :
    StoredWord after 0#usize past word := by
  refine ⟨stored.length, by rw [capacity]; exact stored.bounded, ?_⟩
  intro point
  have coordinate : point.val < past.val := by have := point.isLt; have := stored.length; scalar_tac
  simpa using (cells ⟨point.val, coordinate⟩).trans (by simpa using stored.lookup point)

private def CanonicalTape (scratch : Scratch) (completed usedTags : Usize)
    (keys : List SharedSource.SiteKey) : Prop :=
  ∃ raw : List SiteTag, StoredWord scratch 0#usize usedTags raw ∧
    raw.map Maps.siteTag = keys.flatMap (·.word) ∧
    ∀ index : Usize, index.val < completed.val → ∃ frame,
      dependent_occurrence_shared.frame_at scratch index = ok (.Ok frame) ∧
      frame.site_end.val = ((keys.take (index.val + 1)).flatMap (·.word)).length

private theorem canonical_tape_initial (scratch : Scratch) : CanonicalTape scratch 0#usize 0#usize [] := by
  refine ⟨[], ⟨rfl, by simp, by intro point; exact Fin.elim0 point⟩, rfl, ?_⟩
  intro _ impossible
  simp at impossible

private theorem canonical_tape_step {source : Source} {before after : Scratch}
    {completed usedTags nextCount nextTags : Usize} {cursor nextCursor : Cursor}
    {index : Nat} {closure : SharedSource.Closure (Maps.source source) index}
    {valid : (Maps.source source).Valid} {live : index < (Maps.source source).levels.length}
    {layout : Layout} {address : Address} {meter final : Meter}
    (state : CursorState source before completed usedTags cursor closure)
    (tape : CanonicalTape before completed usedTags closure.cursor.history)
    (checked : StepPost source before completed usedTags cursor closure valid live layout address meter
      (.Ok nextCursor, after, nextCount, nextTags, final)) :
    ∃ nextIndex : Nat, ∃ nextClosure : SharedSource.Closure (Maps.source source) nextIndex,
      CursorState source after nextCount nextTags nextCursor nextClosure ∧
      CanonicalTape after nextCount nextTags nextClosure.cursor.history := by
  obtain ⟨raw, retained, mapped, endpoints⟩ := tape
  obtain ⟨_, _, _, _, tags, tagCells, frameCells, site, frame, advanced, afterState, _, found,
    _, start, finish, _⟩ := checked
  have position : completed.val = index := CursorState.count state
  obtain ⟨storedFrame, word, lastFound, lastKey, _, _, _, window⟩ :=
    afterState.history.lookup completed (by omega)
  have sameFrame : storedFrame = frame := core.result.Result.Ok.inj (Result.ok.inj (lastFound.symm.trans found))
  subst storedFrame
  rw [start, finish] at window
  have keyAt : (closure.advance valid live site).cursor.history[completed.val]? =
      some ⟨closure.cursor.plan, SharedSource.siteWord site⟩ := by
    rw [SharedSource.Closure.advance, SharedSource.Cursor.advance_history]
    have length : closure.cursor.history.length = completed.val := by rw [closure.cursor.length, position]
    simp [length]
  have wordMeaning : word.map Maps.siteTag = SharedSource.siteWord site :=
    congrArg SharedSource.SiteKey.word (Option.some.inj (lastKey.symm.trans keyAt))
  have nextRaw := stored_append (stored_same_cells retained tags tagCells) window
  refine ⟨index + 1, closure.advance valid live site, afterState, raw ++ word, nextRaw, ?_, ?_⟩
  · simp only [List.map_append, mapped, wordMeaning, SharedSource.Closure.advance,
      SharedSource.Cursor.advance_history, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
  · intro prior beforeNext
    by_cases old : prior.val < completed.val
    · obtain ⟨oldFrame, oldFound, oldEnd⟩ := endpoints prior old
      refine ⟨oldFrame, ?_, ?_⟩
      · exact (frame_at_prefix_eq before after prior completed.val old frameCells).trans oldFound
      · simp only [SharedSource.Closure.advance, SharedSource.Cursor.advance_history]
        rw [take_snoc_before _ _ (prior.val + 1) (by rw [closure.cursor.length]; omega)]
        exact oldEnd
    · have coordinate : prior = completed := UScalar.eq_of_val_eq (by omega)
      subst prior
      refine ⟨frame, found, ?_⟩
      rw [finish]
      have length : (closure.advance valid live site).cursor.history.length = completed.val + 1 := by
        rw [(closure.advance valid live site).cursor.length]
        omega
      rw [← length, List.take_length]
      have canonical : (raw ++ word).map Maps.siteTag =
          (closure.advance valid live site).cursor.history.flatMap (·.word) := by
        simp only [List.map_append, mapped, wordMeaning, SharedSource.Closure.advance,
          SharedSource.Cursor.advance_history, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
      have sizes : (raw ++ word).length =
          ((closure.advance valid live site).cursor.history.flatMap (·.word)).length := by
        simpa using congrArg List.length canonical
      have endValue : nextTags.val = (raw ++ word).length := by simpa using nextRaw.length
      omega


private theorem select_loop_tape (source : Source) (layout : Layout) (address : Address)
    (valid : (Maps.source source).Valid) (count : Usize) (countBound : count.val ≤ (Maps.source source).levels.length)
    (scratch : Scratch) (completed usedTags : Usize) (meter : Meter) (cursor : Cursor)
    (meterValid : Cost.Valid meter) (bounded : completed.val ≤ count.val)
    {index : Nat} (closure : SharedSource.Closure (Maps.source source) index)
    (represented : CursorState source scratch completed usedTags cursor closure)
    (tape : CanonicalTape scratch completed usedTags closure.cursor.history) :
    ∃ output, dependent_occurrence_shared.select_steps_loop layout address.scope address.cut address.tags
        scratch completed usedTags meter source.scope source.seed source.levels source.plans source.routes
        source.root_plan count cursor = ok output ∧
      (match output.1 with
      | .Err _ => True
      | .Ok _ => output.2.2.1 = count ∧ Cost.Valid output.2.2.2.2 ∧
        ∃ nextIndex : Nat, ∃ nextClosure : SharedSource.Closure (Maps.source source) nextIndex, ∃ nextCursor : Cursor,
          CursorState source output.2.1 output.2.2.1 output.2.2.2.1 nextCursor nextClosure ∧
          CanonicalTape output.2.1 output.2.2.1 output.2.2.2.1 nextClosure.cursor.history) := by
  let invariant (state : Scratch × Usize × Usize × Meter × Cursor) : Prop :=
    Cost.Valid state.2.2.2.1 ∧ state.2.1.val ≤ count.val ∧
      ∃ currentIndex : Nat, ∃ currentClosure : SharedSource.Closure (Maps.source source) currentIndex,
        CursorState source state.1 state.2.1 state.2.2.1 state.2.2.2.2 currentClosure ∧
        CanonicalTape state.1 state.2.1 state.2.2.1 currentClosure.cursor.history
  let post (output : (core.result.Result Usize OccSharedError) × Scratch × Usize × Usize × Meter) : Prop :=
    match output.1 with
    | .Err _ => True
    | .Ok _ => output.2.2.1 = count ∧ Cost.Valid output.2.2.2.2 ∧
      ∃ nextIndex : Nat, ∃ nextClosure : SharedSource.Closure (Maps.source source) nextIndex, ∃ nextCursor : Cursor,
        CursorState source output.2.1 output.2.2.1 output.2.2.2.1 nextCursor nextClosure ∧
        CanonicalTape output.2.1 output.2.2.1 output.2.2.2.1 nextClosure.cursor.history
  have specification : dependent_occurrence_shared.select_steps_loop layout address.scope address.cut address.tags
      scratch completed usedTags meter source.scope source.seed source.levels source.plans source.routes
      source.root_plan count cursor ⦃ post ⦄ := by
    unfold dependent_occurrence_shared.select_steps_loop
    apply loop.spec_decr_nat (inv := invariant) (measure := fun (_, frames, _, _, _) => count.val - frames.val)
    · rintro ⟨buffer, frames, tags, current, here⟩ ⟨currentValid, frameBound, currentIndex, currentClosure, state, currentTape⟩
      dsimp only at currentValid frameBound state currentTape
      dsimp only
      by_cases ended : frames >= count
      · have full : frames = count := UScalar.eq_of_val_eq (by scalar_tac)
        simp only [dependent_occurrence_shared.select_steps_loop.body, ended, ↓reduceIte, spec_ok]
        exact ⟨full, currentValid, currentIndex, currentClosure, here, state, currentTape⟩
      · have running : frames.val < count.val := by scalar_tac
        have live : currentIndex < (Maps.source source).levels.length := by
          have position := CursorState.count state
          omega
        obtain ⟨⟨result, after, nextFrames, nextTags, final⟩, stepped, checked⟩ :=
          select_step_correspondence source layout address buffer frames tags here currentClosure
            state valid live current currentValid
        cases result with
        | Err error =>
          have actual : dependent_occurrence_shared.select_steps_loop.body layout address.scope address.cut address.tags
              source.scope source.seed source.levels source.plans source.routes source.root_plan count
              buffer frames tags current here = ok (ControlFlow.done (.Err error, after, nextFrames, nextTags, final)) := by
            simp [dependent_occurrence_shared.select_steps_loop.body, ended, stepped,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
          rw [actual]
          simp [post]
        | Ok nextCursor =>
          obtain ⟨nextIndex, nextClosure, afterState, afterTape⟩ := canonical_tape_step state currentTape checked
          have finalValid : Cost.Valid final := checked.1
          have advanced : nextFrames.val = frames.val + 1 := by
            obtain ⟨_, _, _, _, _, _, _, _, _, increment, _⟩ := checked
            exact increment
          have actual : dependent_occurrence_shared.select_steps_loop.body layout address.scope address.cut address.tags
              source.scope source.seed source.levels source.plans source.routes source.root_plan count
              buffer frames tags current here = ok (ControlFlow.cont (after, nextFrames, nextTags, final, nextCursor)) := by
            simp [dependent_occurrence_shared.select_steps_loop.body, ended, stepped,
              core.result.Result.Insts.CoreOpsTry.branch]
          rw [actual]
          simp only [spec_ok]
          exact ⟨⟨finalValid, by change nextFrames.val ≤ count.val; omega,
            nextIndex, nextClosure, afterState, afterTape⟩,
            by omega⟩
    · exact ⟨meterValid, bounded, index, closure, represented, tape⟩
  exact spec_imp_exists specification

private theorem select_steps_tape (source : CheckedSource) (layout : Layout) (address : Address)
    (valid : (Maps.source source.source).Valid) (scratch : Scratch) (meter : Meter) (meterValid : Cost.Valid meter) :
    ∃ output, dependent_occurrence_shared.select_steps source layout address scratch 0#usize 0#usize meter = ok output ∧
      (match output.1 with
      | .Err _ => True
      | .Ok _ => Cost.Valid output.2.2.2.2 ∧
        ∃ nextIndex : Nat, ∃ nextClosure : SharedSource.Closure (Maps.source source.source) nextIndex,
        ∃ nextCursor : Cursor,
          CursorState source.source output.2.1 output.2.2.1 output.2.2.2.1 nextCursor nextClosure ∧
          CanonicalTape output.2.1 output.2.2.1 output.2.2.2.1 nextClosure.cursor.history) := by
  let count := if address.cut < alloc.vec.Vec.len source.source.levels then address.cut else alloc.vec.Vec.len source.source.levels
  let cursor : Cursor := ⟨⟨source.source.root_plan, 0#usize⟩, 0#usize, 0#usize⟩
  let closure : SharedSource.Closure (Maps.source source.source) 0 :=
    ⟨SharedSource.Cursor.initial (Maps.source source.source) valid,
      (Maps.seed source.source.seed).snapshot valid.seed⟩
  have countBound : count.val ≤ (Maps.source source.source).levels.length := by
    have mappedLength : (Maps.source source.source).levels.length = source.source.levels.val.length := by simp [Maps.source]
    rw [mappedLength]
    by_cases before : address.cut < alloc.vec.Vec.len source.source.levels
    · simp only [count, before, ↓reduceIte]
      scalar_tac
    · simp [count, before]
  obtain ⟨output, actual, checked⟩ := select_loop_tape source.source layout address valid count countBound
    scratch 0#usize 0#usize meter cursor meterValid (by simp) closure
    (CursorState.initial source.source scratch valid) (canonical_tape_initial scratch)
  refine ⟨output, ?_, ?_⟩
  · by_cases before : address.cut < alloc.vec.Vec.len source.source.levels <;>
      simpa [dependent_occurrence_shared.select_steps, count, before, cursor] using actual
  · cases resultEq : output.1 with
    | Ok finish => simp only [resultEq] at checked ⊢; exact checked.2
    | Err error => trivial


private theorem select_tape (source : CheckedSource) (layout : Layout) (address : Address)
    (initial : Scratch) (remaining : Usize) (valid : (Maps.source source.source).Valid)
    (run : Run) (returned : dependent_occurrence_shared.select source layout address initial remaining = ok (.Ok run)) :
    ∃ index : Nat, ∃ closure : SharedSource.Closure (Maps.source source.source) index, ∃ cursor : Cursor,
      CursorState source.source run.scratch run.used_frames run.used_tags cursor closure ∧
      CanonicalTape run.scratch run.used_frames run.used_tags closure.cursor.history := by
  let work : Work := ⟨0#usize, 0#usize, 0#usize, 0#usize, 0#usize, 0#usize,
    0#usize, 0#usize, 0#usize, 0#usize, 0#usize⟩
  have initialized : dependent_occurrence_shared.empty_work = ok work := rfl
  let meter : Meter := ⟨work, remaining⟩
  have meterValid : Cost.Valid meter := Cost.initial_valid work remaining initialized
  by_cases scope : address.scope = source.source.scope
  · cases room : Usize.checked_add (alloc.vec.Vec.len address.tags) 1#usize with
    | none => simp [dependent_occurrence_shared.select, initialized, dependent_occurrence_shared.select_inner,
        scope, lift, room] at returned
    | some reserved =>
      obtain ⟨⟨result, buffer, frames, tags, current⟩, selected, meaning⟩ :=
        select_steps_tape source layout address valid initial meter meterValid
      dsimp only [meter] at selected
      cases result with
      | Err error =>
        simp [dependent_occurrence_shared.select, initialized, dependent_occurrence_shared.select_inner,
          scope, lift, room, selected, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at returned
      | Ok input =>
        obtain ⟨currentValid, index, closure, cursor, state, tape⟩ := meaning
        obtain ⟨chargeResult, after, charged, _, _, _, _⟩ := Cost.tick_accounted current .Input currentValid
        cases chargeResult with
        | Err error =>
          simp [dependent_occurrence_shared.select, initialized, dependent_occurrence_shared.select_inner,
            scope, lift, room, selected, charged, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at returned
        | Ok accepted =>
          cases accepted
          by_cases inside : input.val < address.tags.val.length
          · have outside : ¬ address.tags.val.length ≤ input.val := by omega
            obtain ⟨tag, fetched, _⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec address.tags input inside)
            cases tag with
            | Site siteTag =>
              simp [dependent_occurrence_shared.select, initialized, dependent_occurrence_shared.select_inner,
                scope, lift, room, selected, charged, fetched, dependent_occurrence_shared.is_stop,
                core.result.Result.Insts.CoreOpsTry.branch] at returned
            | Stop =>
              obtain ⟨nextResult, advanced⟩ := successor_total input
              cases nextResult with
              | Err error =>
                simp [dependent_occurrence_shared.select, initialized, dependent_occurrence_shared.select_inner,
                  scope, lift, room, selected, charged, outside, fetched, dependent_occurrence_shared.is_stop, advanced,
                  core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at returned
              | Ok next =>
                by_cases exactEnd : next.val = address.tags.val.length
                · simp [dependent_occurrence_shared.select, initialized, dependent_occurrence_shared.select_inner,
                    scope, lift, room, selected, charged, outside, fetched, dependent_occurrence_shared.is_stop, advanced,
                    exactEnd, core.result.Result.Insts.CoreOpsTry.branch] at returned
                  cases returned
                  exact ⟨index, closure, cursor, state, tape⟩
                · simp [dependent_occurrence_shared.select, initialized, dependent_occurrence_shared.select_inner,
                    scope, lift, room, selected, charged, outside, fetched, dependent_occurrence_shared.is_stop, advanced,
                    exactEnd, core.result.Result.Insts.CoreOpsTry.branch] at returned
          · have outside : address.tags.val.length ≤ input.val := by omega
            simp [dependent_occurrence_shared.select, initialized, dependent_occurrence_shared.select_inner,
              scope, lift, room, selected, charged, outside, core.result.Result.Insts.CoreOpsTry.branch] at returned
  · simp [dependent_occurrence_shared.select, initialized, dependent_occurrence_shared.select_inner, scope] at returned


private theorem stored_word_unique {scratch : Scratch} {first past : Usize} {left right : List SiteTag}
    (before : StoredWord scratch first past left) (after : StoredWord scratch first past right) : left = right := by
  have length : left.length = right.length := by have := before.length; have := after.length; omega
  apply List.ext_get length
  intro point firstBound secondBound
  have same := Option.some.inj ((before.lookup ⟨point, firstBound⟩).symm.trans (after.lookup ⟨point, secondBound⟩))
  exact Option.some.inj (congrArg TagSlot.value same)

private theorem stored_history_unique {scratch : Scratch} {completed usedTags : Usize}
    {left right : List SharedSource.SiteKey}
    (before : StoredHistory scratch completed usedTags left) (after : StoredHistory scratch completed usedTags right) :
    left = right := by
  apply List.ext_get (before.count.trans after.count.symm)
  intro point firstBound secondBound
  have inside : point < completed.val := by rw [← before.count]; exact firstBound
  have scalarMaximum : completed.val ≤ Usize.max := by scalar_tac
  have maximum : point ≤ Usize.max := by omega
  let index : Usize := Usize.ofNatCore point (by scalar_tac)
  have coordinate : index.val = point := by simp [index]
  obtain ⟨firstFrame, firstWord, firstFound, firstKey, _, _, _, firstWindow⟩ := before.lookup index (by omega)
  obtain ⟨secondFrame, secondWord, secondFound, secondKey, _, _, _, secondWindow⟩ := after.lookup index (by omega)
  have same : firstFrame = secondFrame := core.result.Result.Ok.inj (Result.ok.inj (firstFound.symm.trans secondFound))
  subst secondFrame
  have words := stored_word_unique firstWindow secondWindow
  have keys : some (left.get ⟨point, firstBound⟩) = some (right.get ⟨point, secondBound⟩) := by
    have equal := firstKey.trans (by simpa [words] using secondKey.symm)
    simpa [coordinate, firstBound, secondBound] using equal
  exact Option.some.inj keys

private theorem encoding_end_tape (run : Run) (cut : Usize) (layout : Layout)
    (keys : List SharedSource.SiteKey)
    (tape : CanonicalTape run.scratch run.used_frames run.used_tags keys) :
    ∃ end1 word, dependent_occurrence_shared.encoding_end ⟨run, cut, layout⟩ = ok (.Ok end1) ∧
      end1.val ≤ run.used_tags.val ∧ StoredWord run.scratch 0#usize end1 word ∧
      word.map Maps.siteTag = (keys.take (visibleCount ⟨run, cut, layout⟩).val).flatMap (·.word) := by
  let view : CutView := ⟨run, cut, layout⟩
  by_cases empty : visibleCount view = 0#usize
  · refine ⟨0#usize, [], ?_, by simp, ⟨rfl, by simp, by intro point; exact Fin.elim0 point⟩, ?_⟩
    · change dependent_occurrence_shared.encoding_end view = _
      simp only [dependent_occurrence_shared.encoding_end, frame_count_exact, bind_tc_ok, empty, ↓reduceIte]
    · have count : (visibleCount view).val = 0 := by rw [empty]; rfl
      simp only [view] at count
      simp [count]
  · obtain ⟨prior, decreased, priorValue⟩ := spec_imp_exists
      (Usize.sub_spec (x := visibleCount view) (y := 1#usize) (by scalar_tac))
    have last : prior.val + 1 = (visibleCount view).val := by
      have := priorValue.1
      scalar_tac
    have visible : (visibleCount view).val ≤ run.used_frames.val := by
      rw [visibleCount_value]
      exact Nat.min_le_right _ _
    obtain ⟨raw, stored, mapped, endpoints⟩ := tape
    obtain ⟨frame, found, endValue⟩ := endpoints prior (by omega)
    let prefixWord := (keys.take (visibleCount view).val).flatMap (·.word)
    have endpoint : frame.site_end.val = prefixWord.length := by
      simpa only [last] using endValue
    have split : keys.flatMap (·.word) = prefixWord ++ (keys.drop (visibleCount view).val).flatMap (·.word) := by
      calc keys.flatMap (·.word) =
          (keys.take (visibleCount view).val ++ keys.drop (visibleCount view).val).flatMap (·.word) :=
          congrArg (List.flatMap SharedSource.SiteKey.word) (List.take_append_drop (visibleCount view).val keys).symm
        _ = _ := List.flatMap_append
    have rawLength : raw.length = run.used_tags.val := by
      simpa using stored.length.symm
    have bounded : frame.site_end.val ≤ raw.length := by
      have size := congrArg List.length (mapped.trans split)
      simp only [List.length_map, List.length_append] at size
      omega
    refine ⟨frame.site_end, raw.take frame.site_end.val, ?_, by omega, ?_, ?_⟩
    · change dependent_occurrence_shared.encoding_end view = _
      have foundView : dependent_occurrence_shared.frame_at view.run.scratch prior = ok (.Ok frame) := found
      simp only [dependent_occurrence_shared.encoding_end, frame_count_exact, bind_tc_ok, if_neg empty,
        decreased, foundView, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    · refine ⟨by simp [List.length_take, Nat.min_eq_left bounded], by have := stored.bounded; omega, ?_⟩
      intro point
      have priorBound : point.val < raw.length := by
        have := point.isLt
        simp only [List.length_take] at this
        omega
      simpa [List.get_eq_getElem] using stored.lookup ⟨point.val, priorBound⟩
    · rw [List.map_take, mapped, split, endpoint, List.take_left]





private def rotateWord : List SharedSource.SiteTag → List SharedSource.SiteTag
  | .left :: .left :: tail => .left :: tail
  | .left :: .right :: tail => .right :: .left :: tail
  | .right :: tail => .right :: .right :: tail
  | word => word

private theorem cast_cut_word {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {first second : LawfulPackets ctx} (same : first = second) (supplied : Nested.Supplied formed first)
    (depth : Nat) (token : (supplied.take depth).Token) :
    SharedSource.tokenWord ((cast (congrArg (Nested.Supplied formed) same) supplied).take depth)
        (Nested.Supplied.castCutToken same supplied depth token) =
      SharedSource.tokenWord (supplied.take depth) token := by
  cases same
  rfl

private theorem reassociate_call_word {ctx : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} {continuation : Nested.Code}
    {annotation : Has ctx origin (.read family.domain)}
    {prescribed : Scheduled.Formed ctx family origin code}
    {body : Nested.Formed (ctx ++ [⟨family, origin⟩]) continuation} {snapshot : LawfulPackets ctx}
    (supplied : Nested.Supplied (.call annotation prescribed body) snapshot)
    (first second third : Scheduled.Code)
    (shape : supplied.source.raw = .choice (.choice first second) third)
    (depth : Nat) (token : (supplied.take (depth + 1)).Token) :
    SharedSource.tokenWord (supplied.reassociateHead.take (depth + 1))
        (supplied.reassociateHeadCutEquiv (depth + 1) token) =
      SharedSource.siteWord (supplied.source.raw.reassociateSites (supplied.headCutView depth token).1) ++
        SharedSource.tokenWord ((supplied.next (supplied.headCutView depth token).1).take depth)
          (supplied.headCutView depth token).2 := by
  cases supplied with
  | call annotation prescribed body snapshot actual compatible next =>
    rcases actual with ⟨raw, formed⟩
    change raw = .choice (.choice first second) third at shape
    subst raw
    rcases token with ⟨site, rest⟩
    cases site with
    | left inner =>
      cases inner with
      | left site => exact congrArg (List.append _) (cast_cut_word _ _ depth rest)
      | right site => exact congrArg (List.append _) (cast_cut_word _ _ depth rest)
    | right site => exact congrArg (List.append _) (cast_cut_word _ _ depth rest)


private def HasAssocHead : {ctx : Context} → {code : Nested.Code} → {formed : Nested.Formed ctx code} →
    {snapshot : LawfulPackets ctx} → Nested.Supplied formed snapshot → Prop
  | _, _, _, _, .done _ => True
  | _, _, _, _, .call _ _ _ _ actual _ _ =>
      ∃ first second third : Scheduled.Code, actual.raw = .choice (.choice first second) third

private theorem reassociate_cut_word {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Nested.Supplied formed snapshot) (head : HasAssocHead supplied)
    (depth : Nat) (token : (supplied.take depth).Token) :
    SharedSource.tokenWord ((SharedSource.reassociateSupplied supplied).take depth)
        ((SharedSource.reassociateTransport supplied).cutEquiv depth token) =
      rotateWord (SharedSource.tokenWord (supplied.take depth) token) := by
  cases supplied with
  | done snapshot => rfl
  | call annotation prescribed body snapshot actual compatible next =>
    let original := Nested.Supplied.call annotation prescribed body snapshot actual compatible next
    cases depth with
    | zero => rfl
    | succ depth =>
      obtain ⟨first, second, third, shape⟩ := head
      have result := reassociate_call_word original first second third shape depth token
      change SharedSource.tokenWord (original.reassociateHead.take (depth + 1))
        (original.reassociateHeadCutEquiv (depth + 1) token) = _
      rw [result]
      rcases actual with ⟨raw, actualFormed⟩
      change raw = .choice (.choice first second) third at shape
      subst raw
      rcases token with ⟨site, rest⟩
      cases site with
      | left inner => cases inner <;> rfl
      | right site => rfl

private theorem source_root_head (source : SharedSource.Source) (valid : source.Valid)
    (live : 0 < source.levels.length) :
    ((SharedSource.Cursor.initial source valid).callData valid live).menu = .original ∧
      ∃ first second third : Scheduled.Code,
        (source.levelRecord 0).actualCode .original = .choice (.choice first second) third := by
  obtain ⟨plan, level, routes, rootLookup, _, kind, levelLookup, menuFormed⟩ :=
    valid.head (by intro empty; simp [empty] at live)
  have planEq : source.planRecord 0 source.rootPlan valid.root = plan :=
    Option.some.inj ((source.planRecord_lookup 0 source.rootPlan valid.root).symm.trans rootLookup)
  have dataKind := ((SharedSource.Cursor.initial source valid).callData valid live).kind
  change (source.planRecord 0 source.rootPlan valid.root).kind = _ at dataKind
  rw [planEq, kind] at dataKind
  have menu : ((SharedSource.Cursor.initial source valid).callData valid live).menu = .original :=
    (SharedSource.PlanKind.call.inj dataKind).1.symm
  have levelEq : source.levelRecord 0 = level :=
    Option.some.inj ((source.levelRecord_lookup 0 live).symm.trans levelLookup)
  have formed := valid.levels 0 (source.levelRecord 0) (source.levelRecord_lookup 0 live)
  rw [← levelEq] at menuFormed
  obtain ⟨first, second, third, inner, outer, inside⟩ := menuFormed
  have shape := original_assoc_shape (source.levelRecord 0) formed first second third inner outer inside
  refine ⟨menu, ((source.levelRecord 0).unfold (first + 1) first).code (source.levelRecord 0).emissions,
    ((source.levelRecord 0).unfold (second + 1) second).code (source.levelRecord 0).emissions,
    ((source.levelRecord 0).unfold (third + 1) third).code (source.levelRecord 0).emissions, ?_⟩
  rw [SharedSource.Level.actualCode, shape, SharedSource.Shape.code, SharedSource.Shape.code]

private theorem source_has_assoc_head (source : SharedSource.Source) (valid : source.Valid) :
    HasAssocHead (source.denote valid) := by
  have all (fuel : Nat) (bound : 0 + fuel = source.levels.length) :
      HasAssocHead (source.denoteFrom valid fuel 0 bound SharedSource.initialContext rfl
        (SharedSource.Cursor.initial source valid) (source.seed.snapshot valid.seed)) := by
    cases fuel with
    | zero => trivial
    | succ fuel =>
      have live : 0 < source.levels.length := by omega
      obtain ⟨menu, first, second, third, shape⟩ := source_root_head source valid live
      dsimp only [SharedSource.Source.denoteFrom, HasAssocHead]
      refine ⟨first, second, third, ?_⟩
      change (source.levelRecord 0).actualCode
        ((SharedSource.Cursor.initial source valid).callData valid live).menu = _
      rw [menu]
      exact shape
  exact all source.levels.length (by omega)


private def HeadWord : List SharedSource.SiteTag → Prop
  | [] => True
  | .left :: .left :: _ => True
  | .left :: .right :: _ => True
  | .right :: _ => True
  | _ => False

private theorem token_head_word {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Nested.Supplied formed snapshot) (head : HasAssocHead supplied)
    (depth : Nat) (token : (supplied.take depth).Token) :
    HeadWord (SharedSource.tokenWord (supplied.take depth) token) := by
  cases supplied with
  | done snapshot => trivial
  | call annotation prescribed body snapshot actual compatible next =>
    cases depth with
    | zero => trivial
    | succ depth =>
      obtain ⟨first, second, third, shape⟩ := head
      rcases actual with ⟨raw, actualFormed⟩
      change raw = .choice (.choice first second) third at shape
      subst raw
      rcases token with ⟨site, rest⟩
      cases site with
      | left inner => cases inner <;> trivial
      | right site => trivial


private def rotateRaw : List SiteTag → List SiteTag
  | .Left :: .Left :: tail => .Left :: tail
  | .Left :: .Right :: tail => .Right :: .Left :: tail
  | .Right :: tail => .Right :: .Right :: tail
  | word => word

private theorem rotateRaw_map (word : List SiteTag) :
    (rotateRaw word).map Maps.siteTag = rotateWord (word.map Maps.siteTag) := by
  cases word with
  | nil => rfl
  | cons first tail =>
    cases first with
    | Right | Gate | Capture _ | Emit => rfl
    | Left =>
      cases tail with
      | nil => rfl
      | cons second tail => cases second <;> rfl

private theorem encoding_inner_layout (scratch : Scratch) (end1 : Usize) (word : List SiteTag)
    (stored : StoredWord scratch 0#usize end1 word) (head : HeadWord (word.map Maps.siteTag))
    (layout : Layout) (buffer : alloc.vec.Vec Tag) (allowance : Usize) :
    ∃ result after used remaining,
      dependent_occurrence_shared.encode_inner scratch end1 layout buffer 0#usize allowance =
        ok (result, after, used, remaining) ∧
      EncodingResult buffer 0#usize allowance
        ((match layout with | .Source => word | .ReassociatedHead => rotateRaw word).map Tag.Site ++ [.Stop]) result after used remaining := by
  have initial := EncodingState.initial buffer 0#usize allowance (by simp)
  cases layout with
  | Source => simpa using encoding_inner_source end1 word stored initial
  | ReassociatedHead =>
    cases word with
    | nil => simpa [rotateRaw] using encoding_inner_empty end1 stored .ReassociatedHead initial
    | cons first tail =>
      cases first with
      | Right => simpa [rotateRaw] using encoding_inner_right end1 tail stored initial
      | Gate | Capture _ | Emit => simp [HeadWord, Maps.siteTag] at head
      | Left =>
        cases tail with
        | nil => simp [HeadWord, Maps.siteTag] at head
        | cons second tail =>
          cases second with
          | Left => simpa [rotateRaw] using encoding_inner_left end1 tail stored initial
          | Right => simpa [rotateRaw] using encoding_inner_middle end1 tail stored initial
          | Gate | Capture _ | Emit => simp [HeadWord, Maps.siteTag] at head

private theorem selected_encoding_word (source : CheckedSource) (layout : Layout) (address : Address)
    (initial : Scratch) (remaining : Usize) (valid : (Maps.source source.source).Valid)
    (run : Run) (returned : dependent_occurrence_shared.select source layout address initial remaining = ok (.Ok run))
    (cut : Usize) (permitted : cut.val ≤ address.cut.val) (viewLayout : Layout) :
    ∃ closure : SharedSource.Closure (Maps.source source.source) (visibleCount ⟨run, cut, viewLayout⟩).val,
      ∃ token : (((Maps.source source.source).denote valid).take cut.val).Token,
      Evaluation.Prefix source.source run.scratch (visibleCount ⟨run, cut, viewLayout⟩) closure.snapshot ∧
      HEq ((((Maps.source source.source).denote valid).take cut.val).final token) closure.snapshot ∧
      ∃ end1 word, dependent_occurrence_shared.encoding_end ⟨run, cut, viewLayout⟩ = ok (.Ok end1) ∧
        end1.val ≤ run.used_tags.val ∧ StoredWord run.scratch 0#usize end1 word ∧
        word.map Maps.siteTag = SharedSource.tokenWord (((Maps.source source.source).denote valid).take cut.val) token := by
  obtain ⟨index, tapeClosure, tapeCursor, tapeState, tape⟩ := select_tape source layout address initial remaining valid run returned
  obtain ⟨_, _, _, _, _, _, _, full, _, fullState, observes⟩ :=
    select_supplied_prefixes source layout address initial remaining valid run returned
  obtain ⟨_, _, _, _, _, closure, token, _, history, packets, words, final, _⟩ := observes cut viewLayout permitted
  have sameHistory := stored_history_unique tapeState.history fullState.history
  obtain ⟨end1, word, ended, endBound, stored, meaning⟩ := encoding_end_tape run cut viewLayout tapeClosure.cursor.history tape
  refine ⟨closure, token, packets, final, end1, word, ended, endBound, stored, ?_⟩
  rw [sameHistory] at meaning
  exact meaning.trans ((congrArg (List.flatMap SharedSource.SiteKey.word) history).symm.trans words.symm)


/-- Every permitted view of an actually selected run serializes its existing
    supplied cut token. The output buffer is separately initialized and charged;
    both layouts retain the same source, whole packets and original continuation. -/
theorem select_encode_supplied (source : CheckedSource) (layout : Layout) (address : Address)
    (initial : Scratch) (remaining : Usize) (valid : (Maps.source source.source).Valid)
    (run : Run) (returned : dependent_occurrence_shared.select source layout address initial remaining = ok (.Ok run))
    (cut : Usize) (permitted : cut.val ≤ address.cut.val) (viewLayout : Layout)
    (buffer : alloc.vec.Vec Tag) (allowance : Usize) :
    let supplied := (Maps.source source.source).denote valid
    let destination := match viewLayout with
      | .Source => supplied
      | .ReassociatedHead => SharedSource.reassociateSupplied supplied
    let view : CutView := ⟨run, cut, viewLayout⟩
    run.source = source ∧ run.requested_cut = address.cut ∧
      ∃ closure : SharedSource.Closure (Maps.source source.source) (visibleCount view).val,
        ∃ token : (supplied.take cut.val).Token, ∃ encodedToken : (destination.take cut.val).Token,
          (viewLayout = .Source → HEq encodedToken token) ∧
          (viewLayout = .ReassociatedHead → HEq encodedToken
            ((SharedSource.reassociateTransport supplied).cutEquiv cut.val token)) ∧
          Evaluation.Prefix source.source run.scratch (visibleCount view) closure.snapshot ∧
          HEq ((supplied.take cut.val).final token) closure.snapshot ∧
          HEq ((destination.take cut.val).final encodedToken) closure.snapshot ∧
          ∃ result, dependent_occurrence_shared.encode view buffer allowance = ok result ∧
            EncodingPost view buffer allowance
              (SharedSource.encodeCut destination source.source.scope.val cut.val encodedToken).tags result := by
  obtain ⟨retained, requested, _⟩ := select_supplied_prefixes source layout address initial remaining valid run returned
  dsimp only
  refine ⟨retained, requested, ?_⟩
  obtain ⟨closure, token, packets, final, end1, word, ended, _, stored, meaning⟩ :=
    selected_encoding_word source layout address initial remaining valid run returned cut permitted viewLayout
  have head : HeadWord (word.map Maps.siteTag) := by
    rw [meaning]
    exact token_head_word _ (source_has_assoc_head _ valid) cut.val token
  obtain ⟨result, after, used, rest, actual, checked⟩ :=
    encoding_inner_layout run.scratch end1 word stored head viewLayout buffer allowance
  cases viewLayout with
  | Source =>
    obtain ⟨output, encoded, post⟩ := encoding_package ⟨run, cut, .Source⟩ buffer allowance end1
      (word.map Tag.Site ++ [.Stop]) ended result after used rest actual checked
    refine ⟨closure, token, token, ?_, ?_, packets, final, final, output, encoded, ?_⟩
    · intro _
      rfl
    · intro impossible
      cases impossible
    · have words : (word.map Tag.Site ++ [Tag.Stop]).map encodingTag =
          SharedSource.packWord (SharedSource.tokenWord (((Maps.source source.source).denote valid).take cut.val) token) := by
        rw [← meaning]
        simp [SharedSource.packWord, encodingTag, List.map_map]
      simpa only [SharedSource.encodeCut, words] using post
  | ReassociatedHead =>
    let supplied := (Maps.source source.source).denote valid
    let action := SharedSource.reassociateTransport supplied
    let target := action.cutEquiv cut.val token
    obtain ⟨output, encoded, post⟩ := encoding_package ⟨run, cut, .ReassociatedHead⟩ buffer allowance end1
      ((rotateRaw word).map Tag.Site ++ [.Stop]) ended result after used rest actual checked
    refine ⟨closure, token, target, ?_, ?_,
      packets, final, (heq_of_eq (action.cut_final cut.val token)).trans final, output, encoded, ?_⟩
    · intro impossible
      cases impossible
    · intro _
      rfl
    · have movedWords := reassociate_cut_word supplied (source_has_assoc_head _ valid) cut.val token
      have words : ((rotateRaw word).map Tag.Site ++ [Tag.Stop]).map encodingTag =
          SharedSource.packWord (SharedSource.tokenWord ((SharedSource.reassociateSupplied supplied).take cut.val) target) := by
        rw [movedWords, ← meaning, ← rotateRaw_map]
        simp [SharedSource.packWord, encodingTag, List.map_map]
      simpa only [SharedSource.encodeCut, words] using post


/-- A successful generated encoding decodes to the transported cut token under
    the existing exact address grammar, with the original whole-prefix snapshot. -/
theorem select_encode_decode (source : CheckedSource) (layout : Layout) (address : Address)
    (initial : Scratch) (remaining : Usize) (valid : (Maps.source source.source).Valid)
    (run : Run) (returned : dependent_occurrence_shared.select source layout address initial remaining = ok (.Ok run))
    (cut : Usize) (permitted : cut.val ≤ address.cut.val) (viewLayout : Layout)
    (buffer : alloc.vec.Vec Tag) (allowance : Usize) (encoded : Encoding)
    (serialized : dependent_occurrence_shared.encode ⟨run, cut, viewLayout⟩ buffer allowance = ok (.Ok encoded)) :
    let supplied := (Maps.source source.source).denote valid
    let destination := match viewLayout with
      | .Source => supplied
      | .ReassociatedHead => SharedSource.reassociateSupplied supplied
    let view : CutView := ⟨run, cut, viewLayout⟩
    run.source = source ∧
      ∃ closure : SharedSource.Closure (Maps.source source.source) (visibleCount view).val,
        ∃ token : (supplied.take cut.val).Token, ∃ encodedToken : (destination.take cut.val).Token,
          (viewLayout = .Source → HEq encodedToken token) ∧
          (viewLayout = .ReassociatedHead → HEq encodedToken
            ((SharedSource.reassociateTransport supplied).cutEquiv cut.val token)) ∧
          Evaluation.Prefix source.source run.scratch (visibleCount view) closure.snapshot ∧
          HEq ((supplied.take cut.val).final token) closure.snapshot ∧
          HEq ((destination.take cut.val).final encodedToken) closure.snapshot ∧
          EncodingPost view buffer allowance
            (SharedSource.encodeCut destination source.source.scope.val cut.val encodedToken).tags (.Ok encoded) ∧
          HEq (SharedSource.decodeCut destination source.source.scope.val
            ⟨encoded.address.scope.val, encoded.address.cut.val, encoded.address.tags.val.map encodingTag⟩) (some encodedToken) := by
  obtain ⟨retained, _, closure, token, target, originalIdentity, headIdentity, packets, final, targetFinal,
      result, actual, post⟩ :=
    select_encode_supplied source layout address initial remaining valid run returned cut permitted viewLayout buffer allowance
  have same : result = .Ok encoded := Result.ok.inj (actual.symm.trans serialized)
  rw [same] at post
  dsimp only
  refine ⟨retained, closure, token, target, originalIdentity, headIdentity, packets, final, targetFinal, post, ?_⟩
  obtain ⟨scope, cutEq, _, _, _, _, tags⟩ := post
  have scopeValue : encoded.address.scope.val = source.source.scope.val := by
    have sameScope : encoded.address.scope = source.source.scope := by simpa only [retained] using scope
    exact congrArg UScalar.val sameScope
  have cutValue : encoded.address.cut.val = cut.val := congrArg UScalar.val cutEq
  have addressEq : (⟨encoded.address.scope.val, encoded.address.cut.val, encoded.address.tags.val.map encodingTag⟩ : SharedSource.Address) =
      SharedSource.encodeCut _ source.source.scope.val cut.val target := by
    change SharedSource.Address.mk _ _ _ = SharedSource.Address.mk _ _ _
    rw [scopeValue, cutValue, tags]
    rfl
  let destination := match viewLayout with
    | .Source => (Maps.source source.source).denote valid
    | .ReassociatedHead => SharedSource.reassociateSupplied ((Maps.source source.source).denote valid)
  have congruent (first second : SharedSource.Address) (same : first = second) :
      HEq (SharedSource.decodeCut destination source.source.scope.val first)
        (SharedSource.decodeCut destination source.source.scope.val second) := by
    cases same
    rfl
  exact (congruent _ _ addressEq).trans (heq_of_eq (SharedSource.decode_encodeCut _ _ _ target))


/-- The three finite boundaries determine the exact separately charged output
    count on every normal outcome, including a refused output prefix. -/
theorem EncodingPost.count (view : CutView) (initial : alloc.vec.Vec Tag) (allowance : Usize)
    (target : List SharedSource.Tag) (output : core.result.Result Encoding EncodingRefusal)
    (post : EncodingPost view initial allowance target output) :
    (match output with
    | .Ok encoded => encoded.written.val
    | .Err refusal => refusal.written.val) = min target.length (min initial.val.length allowance.val) := by
  cases output with
  | Ok encoded =>
    obtain ⟨_, _, _, complete, capacity, charge, _⟩ := post
    dsimp only
    omega
  | Err refusal =>
    obtain ⟨_, capacity, incomplete, charge, _, _, reason⟩ := post
    dsimp only
    rcases reason with full | exhausted <;> omega



end Minerva.Verification.DependentPayload.OccurrenceShared.Navigation

/- Exact public declaration axiom guards. -/

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.opposite' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.opposite

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.visibleCount' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.visibleCount

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.view_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.view_exact

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.restrict_exact' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.restrict_exact

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.restrict_refusal' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.restrict_refusal

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.restrict_success_iff' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.restrict_success_iff

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.restrict_identity' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.restrict_identity

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.restrict_composition' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.restrict_composition

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.transport_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.transport_exact

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.transport_involution' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.transport_involution

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.restrict_transport' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.restrict_transport

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.retained_source_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.retained_source_exact

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.prefix_seed_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.prefix_seed_exact

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.transport_keeps_run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.transport_keeps_run

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.restrict_keeps_run' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.restrict_keeps_run

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.frame_count_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.frame_count_exact

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.visibleCount_value' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.visibleCount_value

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.frame_lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.frame_lookup

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.frame_outside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.frame_outside

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.frame_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.frame_transport

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.release_of_last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.release_of_last

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.release_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.release_zero

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.available_of_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.available_of_release

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.evaluate_site' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.evaluate_site

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.store_at_site' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.store_at_site


/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.inputAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.inputAt

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.inputLength' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.inputLength

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.inputAt_bound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.inputAt_bound

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.read_input_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.read_input_total

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.successor_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.successor_total

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.successor_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.successor_value

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.max_release_total' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.max_release_total

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_step_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_step_total

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_step_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_step_progress

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_step_done' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_step_done

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_loop_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_loop_total

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_loop_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_loop_sound

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_original_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_original_total

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_original_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_original_sound

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_original_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_original_word

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_original_site' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_original_site

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_original_word_site' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_original_word_site

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.assoc_parts_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.assoc_parts_total

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.start_site_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.start_site_total

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_total

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_sound

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_word_site' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_word_site

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_loop_released' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_loop_released

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_released' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_released

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.successor_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.successor_success

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.write_tag_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.write_tag_total

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.write_tag_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.write_tag_success

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.read_input_available' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.read_input_available

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.copy_word_plain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.copy_word_plain

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.copy_word_head_site' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.copy_word_head_site

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.case_word_equal_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.case_word_equal_exact

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.select_case_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.select_case_exact

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.route_next_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.route_next_closed

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.route_next_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.route_next_current

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.route_next_prior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.route_next_prior

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.StoredWord' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.StoredWord

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.StoredHistory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.StoredHistory

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.CursorState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.CursorState

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.ConsumedSite' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.ConsumedSite

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.StepPost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.StepPost

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.select_step_correspondence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.select_step_correspondence

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_step_accounted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_step_accounted

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.assoc_parts_accounted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.assoc_parts_accounted

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.start_site_accounted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.start_site_accounted

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.start_site_node_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.start_site_node_bound

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_loop_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_loop_bounded

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_bounded

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.assoc_raw_shape' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.assoc_raw_shape

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.swap_raw_shape' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.swap_raw_shape

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.walk_site_complete

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.select_supplied_prefixes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.select_supplied_prefixes

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.select_supplied_restriction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.select_supplied_restriction

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.select_supplied_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.select_supplied_frame

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.select_supplied_head_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.select_supplied_head_transport

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.encode_push_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.encode_push_capacity

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.encode_push_resource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.encode_push_resource

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.encode_push_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.encode_push_success

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.encodingTag' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.encodingTag

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.EncodingPost' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.EncodingPost

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.select_encode_supplied' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.select_encode_supplied

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.select_encode_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.select_encode_decode

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.EncodingPost.count' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Navigation.EncodingPost.count
