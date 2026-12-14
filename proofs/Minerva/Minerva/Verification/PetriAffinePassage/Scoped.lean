import Minerva.Verification.PetriAffinePassage.Basic
import Minerva.Process.Scoped.CoordinationCompleteness
import Mathlib.Data.Fin.VecNotation

/-! Actual generated caller results determine a complete ranked coordination source.
Owners and records remain in the call-indexed interpretation; scoped names carry coordination only.
-/

namespace Minerva.Verification.PetriAffinePassage.Scoped

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open MinervaOrder.Spine
open Minerva.Process.Scoped.CoordinationGraph

structure Emission (call : Call) where
  vertices : ℕ
  edges : ℕ
  graph : Graph vertices edges
  meaning : Interpretation graph (protocol call)
  initialMeaning : meaning.endpoint graph.initial = initial
  bounds : vertices ≤ 5 ∧ edges ≤ 4
  prefixes : ∀ vertex, ∃ word, Prefix call word (meaning.endpoint vertex)

/-- The private graph family uses increasing indices and decreasing residual rank. -/
private def line (count : ℕ) : Graph (count + 1) count where
  initial := 0
  source edge := ⟨edge.val, by omega⟩
  target edge := ⟨edge.val + 1, by omega⟩
  rank vertex := count - vertex.val
  decreases edge := by
    have bound := edge.isLt
    change count - (edge.val + 1) < count - edge.val
    omega

private theorem pending_step_iff (call : Call) (event : ProtocolLabel) (next : ProtocolState) :
    (protocol call).step initial event next ↔
      ∃ reply, Petri.AffineResult.normalize (hybrid.execute call.owner call.request call.commit) =
        ok reply ∧ event = .upstream reply ∧ next = .upstream (.returned reply) := by
  constructor
  · intro step
    cases step with
    | upstream first =>
        cases first with
        | returned reply actual => exact ⟨_, actual, rfl, rfl⟩
    | handoff _ accepted => simp [accept] at accepted
  · rintro ⟨reply, actual, rfl, rfl⟩
    exact .upstream (.returned reply actual)

private theorem pending_normal_iff (call : Call) (reply : Reply)
    (actual : Petri.AffineResult.normalize (hybrid.execute call.owner call.request call.commit) = ok reply)
    (event : ProtocolLabel) (next : ProtocolState) :
    (protocol call).step initial event next ↔
      event = .upstream reply ∧ next = .upstream (.returned reply) := by
  rw [pending_step_iff]
  constructor
  · rintro ⟨other, returned, label, target⟩
    have same := Result.ok.inj (actual.symm.trans returned)
    subst other
    exact ⟨label, target⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨reply, actual, rfl, rfl⟩

private theorem committed_step_iff (call : Call) (retired : affine.AffineContent) (middle : Owner)
    (event : ProtocolLabel) (next : ProtocolState) :
    (protocol call).step (.upstream (.returned (.Ok retired, middle))) event next ↔
      event = .handoff ∧ next = .downstream (.returned (.Ok retired, middle)) (retired, middle)
        (.selecting (retired, middle)) := by
  constructor
  · intro step
    cases step with
    | upstream first => cases first
    | handoff _ accepted =>
        have same : (retired, middle) = _ := Option.some.inj accepted
        subst_vars
        exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .handoff (first_returned_terminal call _) rfl

private theorem selecting_refused_iff (call : Call) (retired source : affine.AffineContent)
    (middle : Owner) (numerator : Std.U64) (error : affine.AffineDurationError)
    (selected : selectActual middle = ok ⟨source, numerator, .Err error⟩)
    (event : ProtocolLabel) (next : ProtocolState) :
    (protocol call).step
        (.downstream (.returned (.Ok retired, middle)) (retired, middle) (.selecting (retired, middle)))
        event next ↔
      event = .downstream (.selection ⟨source, numerator, .Err error⟩) ∧
        next = .downstream (.returned (.Ok retired, middle)) (retired, middle)
          (.returned (retired, middle) middle (.SelectionRefused retired source error)) := by
  constructor
  · intro step
    cases step with
    | downstream tail =>
        cases tail with
        | refused payload otherSource otherNumerator otherError actual =>
            have same := Result.ok.inj (selected.symm.trans actual)
            cases same
            exact ⟨rfl, rfl⟩
        | selected payload otherSource otherNumerator duration actual =>
            have same := Result.ok.inj (selected.symm.trans actual)
            cases same
  · rintro ⟨rfl, rfl⟩
    exact .downstream (.refused _ source numerator error selected)

private theorem selecting_selected_iff (call : Call) (retired source : affine.AffineContent)
    (middle : Owner) (numerator : Std.U64) (duration : affine.AffineDuration)
    (selected : selectActual middle = ok ⟨source, numerator, .Ok duration⟩)
    (event : ProtocolLabel) (next : ProtocolState) :
    (protocol call).step
        (.downstream (.returned (.Ok retired, middle)) (retired, middle) (.selecting (retired, middle)))
        event next ↔
      event = .downstream (.selection ⟨source, numerator, .Ok duration⟩) ∧
        next = .downstream (.returned (.Ok retired, middle)) (retired, middle)
          (.awaiting (retired, middle) source numerator duration) := by
  constructor
  · intro step
    cases step with
    | downstream tail =>
        cases tail with
        | refused payload otherSource otherNumerator error actual =>
            have same := Result.ok.inj (selected.symm.trans actual)
            cases same
        | selected payload otherSource otherNumerator otherDuration actual =>
            have same := Result.ok.inj (selected.symm.trans actual)
            cases same
            exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .downstream (.selected _ source numerator duration selected)

private theorem awaiting_step_iff (call : Call) (retired source : affine.AffineContent)
    (middle : Owner) (numerator : Std.U64) (duration : affine.AffineDuration)
    (event : ProtocolLabel) (next : ProtocolState) :
    (protocol call).step
        (.downstream (.returned (.Ok retired, middle)) (retired, middle)
          (.awaiting (retired, middle) source numerator duration)) event next ↔
      ∃ reply, Petri.AffineResult.normalize (hybrid.execute middle (.Delay duration) call.nextCommit) =
        ok reply ∧ event = .downstream (.attempt reply) ∧
        next = .downstream (.returned (.Ok retired, middle)) (retired, middle)
          (.returned (retired, middle) reply.2
            (.Selected retired source numerator duration (Petri.AffineResult.handoff reply.1))) := by
  constructor
  · intro step
    cases step with
    | downstream tail =>
        cases tail with
        | attempted payload source numerator duration reply actual => exact ⟨reply, actual, rfl, rfl⟩
  · rintro ⟨reply, actual, rfl, rfl⟩
    exact .downstream (.attempted _ source numerator duration reply actual)

private theorem awaiting_normal_iff (call : Call) (retired source : affine.AffineContent)
    (middle : Owner) (numerator : Std.U64) (duration : affine.AffineDuration) (reply : Reply)
    (actual : Petri.AffineResult.normalize (hybrid.execute middle (.Delay duration) call.nextCommit) =
      ok reply) (event : ProtocolLabel) (next : ProtocolState) :
    (protocol call).step
        (.downstream (.returned (.Ok retired, middle)) (retired, middle)
          (.awaiting (retired, middle) source numerator duration)) event next ↔
      event = .downstream (.attempt reply) ∧
        next = .downstream (.returned (.Ok retired, middle)) (retired, middle)
          (.returned (retired, middle) reply.2
            (.Selected retired source numerator duration (Petri.AffineResult.handoff reply.1))) := by
  rw [awaiting_step_iff]
  constructor
  · rintro ⟨other, returned, label, target⟩
    have same := Result.ok.inj (actual.symm.trans returned)
    subst other
    exact ⟨label, target⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨reply, actual, rfl, rfl⟩

private def noFirst (call : Call) : Emission call where
  vertices := 1
  edges := 0
  graph := line 0
  meaning := ⟨fun _ => initial, Fin.elim0, fun edge => Fin.elim0 edge⟩
  initialMeaning := rfl
  bounds := by omega
  prefixes _ := ⟨[], .empty⟩

private def firstStop (call : Call) (reason : Petri.AffineSupport.Stop) (middle : Owner)
    (actual : Petri.AffineResult.normalize (hybrid.execute call.owner call.request call.commit) =
      ok (.Err reason, middle)) : Emission call where
  vertices := 2
  edges := 1
  graph := line 1
  meaning :=
    { endpoint := ![initial, .upstream (.returned (.Err reason, middle))]
      event := ![.upstream (.Err reason, middle)]
      steps edge := by
        fin_cases edge
        exact .upstream (.returned _ actual) }
  initialMeaning := rfl
  bounds := by omega
  prefixes vertex := by
    fin_cases vertex
    · exact ⟨[], .empty⟩
    · exact ⟨_, .first _ actual⟩

private def noSelection (call : Call) (retired : affine.AffineContent) (middle : Owner)
    (actual : Petri.AffineResult.normalize (hybrid.execute call.owner call.request call.commit) =
      ok (.Ok retired, middle)) : Emission call where
  vertices := 3
  edges := 2
  graph := line 2
  meaning :=
    { endpoint := ![initial, .upstream (.returned (.Ok retired, middle)),
        .downstream (.returned (.Ok retired, middle)) (retired, middle) (.selecting (retired, middle))]
      event := ![.upstream (.Ok retired, middle), .handoff]
      steps edge := by
        fin_cases edge
        · exact .upstream (.returned _ actual)
        · exact .handoff (first_returned_terminal call _) rfl }
  initialMeaning := rfl
  bounds := by omega
  prefixes vertex := by
    fin_cases vertex
    · exact ⟨[], .empty⟩
    · exact ⟨_, .first _ actual⟩
    · exact ⟨_, .accepted _ _ actual⟩

private def selectionStop (call : Call) (retired source : affine.AffineContent) (middle : Owner)
    (numerator : Std.U64) (error : affine.AffineDurationError)
    (actual : Petri.AffineResult.normalize (hybrid.execute call.owner call.request call.commit) =
      ok (.Ok retired, middle))
    (selected : selectActual middle = ok ⟨source, numerator, .Err error⟩) : Emission call where
  vertices := 4
  edges := 3
  graph := line 3
  meaning :=
    { endpoint := ![initial, .upstream (.returned (.Ok retired, middle)),
        .downstream (.returned (.Ok retired, middle)) (retired, middle) (.selecting (retired, middle)),
        .downstream (.returned (.Ok retired, middle)) (retired, middle)
          (.returned (retired, middle) middle (.SelectionRefused retired source error))]
      event := ![.upstream (.Ok retired, middle), .handoff,
        .downstream (.selection ⟨source, numerator, .Err error⟩)]
      steps edge := by
        fin_cases edge
        · exact .upstream (.returned _ actual)
        · exact .handoff (first_returned_terminal call _) rfl
        · exact .downstream (.refused _ source numerator error selected) }
  initialMeaning := rfl
  bounds := by omega
  prefixes vertex := by
    fin_cases vertex
    · exact ⟨[], .empty⟩
    · exact ⟨_, .first _ actual⟩
    · exact ⟨_, .accepted _ _ actual⟩
    · exact ⟨_, .refused _ _ _ _ _ actual selected⟩

private def noSecond (call : Call) (retired source : affine.AffineContent) (middle : Owner)
    (numerator : Std.U64) (duration : affine.AffineDuration)
    (actual : Petri.AffineResult.normalize (hybrid.execute call.owner call.request call.commit) =
      ok (.Ok retired, middle))
    (selected : selectActual middle = ok ⟨source, numerator, .Ok duration⟩) : Emission call where
  vertices := 4
  edges := 3
  graph := line 3
  meaning :=
    { endpoint := ![initial, .upstream (.returned (.Ok retired, middle)),
        .downstream (.returned (.Ok retired, middle)) (retired, middle) (.selecting (retired, middle)),
        .downstream (.returned (.Ok retired, middle)) (retired, middle)
          (.awaiting (retired, middle) source numerator duration)]
      event := ![.upstream (.Ok retired, middle), .handoff,
        .downstream (.selection ⟨source, numerator, .Ok duration⟩)]
      steps edge := by
        fin_cases edge
        · exact .upstream (.returned _ actual)
        · exact .handoff (first_returned_terminal call _) rfl
        · exact .downstream (.selected _ source numerator duration selected) }
  initialMeaning := rfl
  bounds := by omega
  prefixes vertex := by
    fin_cases vertex
    · exact ⟨[], .empty⟩
    · exact ⟨_, .first _ actual⟩
    · exact ⟨_, .accepted _ _ actual⟩
    · exact ⟨_, .selected _ _ _ _ _ actual selected⟩

private def secondReturn (call : Call) (retired source : affine.AffineContent) (middle : Owner)
    (numerator : Std.U64) (duration : affine.AffineDuration) (reply : Reply)
    (actual : Petri.AffineResult.normalize (hybrid.execute call.owner call.request call.commit) =
      ok (.Ok retired, middle))
    (selected : selectActual middle = ok ⟨source, numerator, .Ok duration⟩)
    (attempted : Petri.AffineResult.normalize (hybrid.execute middle (.Delay duration) call.nextCommit) =
      ok reply) : Emission call where
  vertices := 5
  edges := 4
  graph := line 4
  meaning :=
    { endpoint := ![initial, .upstream (.returned (.Ok retired, middle)),
        .downstream (.returned (.Ok retired, middle)) (retired, middle) (.selecting (retired, middle)),
        .downstream (.returned (.Ok retired, middle)) (retired, middle)
          (.awaiting (retired, middle) source numerator duration),
        .downstream (.returned (.Ok retired, middle)) (retired, middle)
          (.returned (retired, middle) reply.2
            (.Selected retired source numerator duration (Petri.AffineResult.handoff reply.1)))]
      event := ![.upstream (.Ok retired, middle), .handoff,
        .downstream (.selection ⟨source, numerator, .Ok duration⟩), .downstream (.attempt reply)]
      steps edge := by
        fin_cases edge
        · exact .upstream (.returned _ actual)
        · exact .handoff (first_returned_terminal call _) rfl
        · exact .downstream (.selected _ source numerator duration selected)
        · exact .downstream (.attempted _ source numerator duration reply attempted) }
  initialMeaning := rfl
  bounds := by omega
  prefixes vertex := by
    fin_cases vertex
    · exact ⟨[], .empty⟩
    · exact ⟨_, .first _ actual⟩
    · exact ⟨_, .accepted _ _ actual⟩
    · exact ⟨_, .selected _ _ _ _ _ actual selected⟩
    · exact ⟨_, .second _ _ _ _ _ _ actual selected attempted⟩

private theorem noFirst_complete (call : Call)
    (unavailable : ∀ reply, Petri.AffineResult.normalize
      (hybrid.execute call.owner call.request call.commit) ≠ ok reply) :
    (noFirst call).meaning.OutgoingComplete := by
  intro vertex event next step
  obtain ⟨reply, actual, _, _⟩ := (pending_step_iff call event next).mp step
  exact False.elim (unavailable reply actual)

private theorem firstStop_complete (call : Call) (reason : Petri.AffineSupport.Stop) (middle : Owner)
    (actual : Petri.AffineResult.normalize (hybrid.execute call.owner call.request call.commit) =
      ok (.Err reason, middle)) : (firstStop call reason middle actual).meaning.OutgoingComplete := by
  intro vertex event next step
  fin_cases vertex
  · obtain ⟨rfl, rfl⟩ := (pending_normal_iff call _ actual event next).mp step
    exact ⟨(0 : Fin 1), rfl, rfl, rfl⟩
  · change (protocol call).step (.upstream (.returned (.Err reason, middle))) event next at step
    exact False.elim (packet_terminal call
      (state := .upstream (.returned (.Err reason, middle))) (owner := middle)
      (result := record call (Petri.AffineCaller.stoppedOutcome reason)) rfl event next step)

private theorem noSelection_complete (call : Call) (retired : affine.AffineContent) (middle : Owner)
    (actual : Petri.AffineResult.normalize (hybrid.execute call.owner call.request call.commit) =
      ok (.Ok retired, middle)) (unavailable : ∀ selected, selectActual middle ≠ ok selected) :
    (noSelection call retired middle actual).meaning.OutgoingComplete := by
  intro vertex event next step
  fin_cases vertex
  · obtain ⟨rfl, rfl⟩ := (pending_normal_iff call _ actual event next).mp step
    exact ⟨(0 : Fin 2), rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := (committed_step_iff call retired middle event next).mp step
    exact ⟨(1 : Fin 2), rfl, rfl, rfl⟩
  · change (protocol call).step
      (.downstream (.returned (.Ok retired, middle)) (retired, middle) (.selecting (retired, middle)))
      event next at step
    cases step with
    | downstream tail =>
        cases tail with
        | refused payload source numerator error selected => exact False.elim (unavailable _ selected)
        | selected payload source numerator duration selected => exact False.elim (unavailable _ selected)

private theorem selectionStop_complete (call : Call) (retired source : affine.AffineContent)
    (middle : Owner) (numerator : Std.U64) (error : affine.AffineDurationError)
    (actual : Petri.AffineResult.normalize (hybrid.execute call.owner call.request call.commit) =
      ok (.Ok retired, middle))
    (selected : selectActual middle = ok ⟨source, numerator, .Err error⟩) :
    (selectionStop call retired source middle numerator error actual selected).meaning.OutgoingComplete := by
  intro vertex event next step
  fin_cases vertex
  · obtain ⟨rfl, rfl⟩ := (pending_normal_iff call _ actual event next).mp step
    exact ⟨(0 : Fin 3), rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := (committed_step_iff call retired middle event next).mp step
    exact ⟨(1 : Fin 3), rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ :=
      (selecting_refused_iff call retired source middle numerator error selected event next).mp step
    exact ⟨(2 : Fin 3), rfl, rfl, rfl⟩
  · change (protocol call).step
      (.downstream (.returned (.Ok retired, middle)) (retired, middle)
        (.returned (retired, middle) middle (.SelectionRefused retired source error))) event next at step
    cases step with
    | downstream tail => cases tail

private theorem noSecond_complete (call : Call) (retired source : affine.AffineContent) (middle : Owner)
    (numerator : Std.U64) (duration : affine.AffineDuration)
    (actual : Petri.AffineResult.normalize (hybrid.execute call.owner call.request call.commit) =
      ok (.Ok retired, middle))
    (selected : selectActual middle = ok ⟨source, numerator, .Ok duration⟩)
    (unavailable : ∀ reply, Petri.AffineResult.normalize
      (hybrid.execute middle (.Delay duration) call.nextCommit) ≠ ok reply) :
    (noSecond call retired source middle numerator duration actual selected).meaning.OutgoingComplete := by
  intro vertex event next step
  fin_cases vertex
  · obtain ⟨rfl, rfl⟩ := (pending_normal_iff call _ actual event next).mp step
    exact ⟨(0 : Fin 3), rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := (committed_step_iff call retired middle event next).mp step
    exact ⟨(1 : Fin 3), rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ :=
      (selecting_selected_iff call retired source middle numerator duration selected event next).mp step
    exact ⟨(2 : Fin 3), rfl, rfl, rfl⟩
  · obtain ⟨reply, returned, _, _⟩ :=
      (awaiting_step_iff call retired source middle numerator duration event next).mp step
    exact False.elim (unavailable reply returned)

private theorem secondReturn_complete (call : Call) (retired source : affine.AffineContent) (middle : Owner)
    (numerator : Std.U64) (duration : affine.AffineDuration) (reply : Reply)
    (actual : Petri.AffineResult.normalize (hybrid.execute call.owner call.request call.commit) =
      ok (.Ok retired, middle))
    (selected : selectActual middle = ok ⟨source, numerator, .Ok duration⟩)
    (attempted : Petri.AffineResult.normalize (hybrid.execute middle (.Delay duration) call.nextCommit) =
      ok reply) :
    (secondReturn call retired source middle numerator duration reply actual selected attempted).meaning.OutgoingComplete := by
  intro vertex event next step
  fin_cases vertex
  · obtain ⟨rfl, rfl⟩ := (pending_normal_iff call _ actual event next).mp step
    exact ⟨(0 : Fin 4), rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := (committed_step_iff call retired middle event next).mp step
    exact ⟨(1 : Fin 4), rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ :=
      (selecting_selected_iff call retired source middle numerator duration selected event next).mp step
    exact ⟨(2 : Fin 4), rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ :=
      (awaiting_normal_iff call retired source middle numerator duration reply attempted event next).mp step
    exact ⟨(3 : Fin 4), rfl, rfl, rfl⟩
  · change (protocol call).step
      (.downstream (.returned (.Ok retired, middle)) (retired, middle)
        (.returned (retired, middle) reply.2
          (.Selected retired source numerator duration (Petri.AffineResult.handoff reply.1)))) event next at step
    cases step with
    | downstream tail => cases tail

/-- Result specialization starts from the call, never a supplied history or successful path. -/
def emit (call : Call) : Emission call :=
  match first : Petri.AffineResult.normalize (hybrid.execute call.owner call.request call.commit) with
  | .fail _ | .div => noFirst call
  | .ok (.Err reason, middle) => firstStop call reason middle first
  | .ok (.Ok retired, middle) =>
      match selected : selectActual middle with
      | .fail _ | .div => noSelection call retired middle first
      | .ok ⟨source, numerator, .Err error⟩ =>
          selectionStop call retired source middle numerator error first selected
      | .ok ⟨source, numerator, .Ok duration⟩ =>
          match attempted : Petri.AffineResult.normalize
              (hybrid.execute middle (.Delay duration) call.nextCommit) with
          | .fail _ | .div => noSecond call retired source middle numerator duration first selected
          | .ok reply => secondReturn call retired source middle numerator duration reply first selected attempted

theorem emit_initial (call : Call) :
    (emit call).meaning.endpoint (emit call).graph.initial = initial := (emit call).initialMeaning

theorem emit_bounds (call : Call) : (emit call).vertices ≤ 5 ∧ (emit call).edges ≤ 4 := (emit call).bounds

theorem emit_prefix (call : Call) (vertex : Fin (emit call).vertices) :
    ∃ word, Prefix call word ((emit call).meaning.endpoint vertex) := (emit call).prefixes vertex

theorem emit_actual (call : Call) (vertex : Fin (emit call).vertices) :
    actualPrefix call ((emit call).meaning.endpoint vertex) := by
  obtain ⟨word, classification⟩ := emit_prefix call vertex
  exact path_actual call (classification.path call)

theorem emit_sound (call : Call) (edge : Fin (emit call).edges) :
    (protocol call).step ((emit call).meaning.endpoint ((emit call).graph.source edge))
      ((emit call).meaning.event edge) ((emit call).meaning.endpoint ((emit call).graph.target edge)) :=
  (emit call).meaning.steps edge

/-- Completeness independently inverts every semantic successor of every represented vertex. -/
theorem emit_outgoing_complete (call : Call) : (emit call).meaning.OutgoingComplete := by
  unfold emit
  split <;> dsimp only
  · apply noFirst_complete
    intro reply
    simp_all
  · apply noFirst_complete
    intro reply
    simp_all
  · exact firstStop_complete _ _ _ _
  · split <;> dsimp only
    · apply noSelection_complete
      intro selected
      simp_all
    · apply noSelection_complete
      intro selected
      simp_all
    · exact selectionStop_complete _ _ _ _ _ _ _ _
    · split <;> dsimp only
      · apply noSecond_complete
        intro reply
        simp_all
      · apply noSecond_complete
        intro reply
        simp_all
      · exact secondReturn_complete _ _ _ _ _ _ _ _ _ _

/-- An outer generated failure cannot acquire a returned packet at any represented prefix. -/
theorem emit_no_packet_of_failure (call : Call) (error : Error)
    (failed : hybrid.contact.execute call.owner call.request call.commit call.nextCommit = fail error)
    (vertex : Fin (emit call).vertices) :
    returnedPacket call ((emit call).meaning.endpoint vertex) = none := by
  cases packet : returnedPacket call ((emit call).meaning.endpoint vertex) with
  | none => rfl
  | some pair =>
      rcases pair with ⟨owner, result⟩
      have returned := actual_return call (emit_actual call vertex) packet
      rw [evaluate_eq_generated, failed] at returned
      cases returned

/-- Divergence likewise supplies no fictitious returned owner or record. -/
theorem emit_no_packet_of_divergence (call : Call)
    (diverged : hybrid.contact.execute call.owner call.request call.commit call.nextCommit = div)
    (vertex : Fin (emit call).vertices) :
    returnedPacket call ((emit call).meaning.endpoint vertex) = none := by
  cases packet : returnedPacket call ((emit call).meaning.endpoint vertex) with
  | none => rfl
  | some pair =>
      rcases pair with ⟨owner, result⟩
      have returned := actual_return call (emit_actual call vertex) packet
      rw [evaluate_eq_generated, diverged] at returned
      cases returned


/-- Existing scoped source specialized from the actual generated call. -/
def program (call : Call) : Minerva.Process.Scoped.Source :=
  Minerva.Process.Scoped.CoordinationGraph.source (emit call).graph

def observe (call : Call) (word : List Minerva.Process.Scoped.Action) : List ProtocolLabel :=
  (word.flatMap observed).map (emit call).meaning.event

/-- Every raw reduction prefix retains its full interpreted protocol endpoint. -/
theorem project_reduction_path (call : Call)
    {word : List Minerva.Process.Scoped.Action} {next : Minerva.Process.Scoped.State}
    (path : Minerva.Process.Scoped.system.Path word (program call).initial next) :
    ∃ after : Configuration (emit call).vertices (emit call).edges,
      next = state (emit call).graph after ∧ Available (emit call).graph after ∧
      (protocol call).Path (observe call word) initial
        ((emit call).meaning.endpoint (after.phase.vertex (emit call).graph)) ∧
      Prefix call (observe call word)
        ((emit call).meaning.endpoint (after.phase.vertex (emit call).graph)) ∧
      actualPrefix call ((emit call).meaning.endpoint (after.phase.vertex (emit call).graph)) := by
  obtain ⟨after, same, available, run⟩ := (emit call).meaning.run_project path
  have projected : (protocol call).Path (observe call word) initial
      ((emit call).meaning.endpoint (after.phase.vertex (emit call).graph)) := by
    simpa only [observe, emit_initial] using run
  exact ⟨after, same, available, projected, path_prefix call projected, path_actual call projected⟩

/-- Completeness lifts every rooted protocol word into its exact scoped realization. -/
theorem realize_protocol_path (call : Call) {word : List ProtocolLabel} {next : ProtocolState}
    (path : (protocol call).Path word initial next) :
    ∃ (finish : Fin (emit call).vertices) (arrows : List (Fin (emit call).edges))
        (after : Configuration (emit call).vertices (emit call).edges),
      (emit call).graph.system.Path arrows (emit call).graph.initial finish ∧
      arrows.map (emit call).meaning.event = word ∧ (emit call).meaning.endpoint finish = next ∧
      Minerva.Process.Scoped.system.Path
        (entryAction (emit call).graph .initial :: arrows.flatMap (edgeWord (emit call).graph))
        (program call).initial (state (emit call).graph after) ∧
      after.phase = opened (emit call).graph finish ∧ Available (emit call).graph after := by
  have rooted : (protocol call).Path word ((emit call).meaning.endpoint (emit call).graph.initial) next := by
    simpa only [emit_initial] using path
  obtain ⟨finish, arrows, lifted, mapped, represented⟩ :=
    (emit call).meaning.path_lift (emit_outgoing_complete call) rooted
  obtain ⟨after, run, phase, available⟩ := Minerva.Process.Scoped.CoordinationGraph.realize (emit call).graph lifted
  exact ⟨finish, arrows, after, lifted, mapped, represented, run, phase, available⟩


/-- Normal caller returns have terminal scoped realizations with the same full packet. -/
theorem caller_return_iff_terminal_realization (call : Call) (owner : Owner)
    (result : hybrid.contact.Record) :
    hybrid.contact.execute call.owner call.request call.commit call.nextCommit = ok (owner, result) ↔
      ∃ (word : List Minerva.Process.Scoped.Action)
        (after : Configuration (emit call).vertices (emit call).edges),
        Minerva.Process.Scoped.system.Path word (program call).initial (state (emit call).graph after) ∧
        Minerva.Process.Scoped.system.Terminal (state (emit call).graph after) ∧
        returnedPacket call ((emit call).meaning.endpoint (after.phase.vertex (emit call).graph)) =
          some (owner, result) ∧ word.length ≤ 13 := by
  constructor
  · intro returned
    obtain ⟨word, endpoint, path, packet⟩ := (caller_return_iff call owner result).mp returned
    obtain ⟨finish, arrows, after, lifted, mapped, represented, run, phase, available⟩ :=
      realize_protocol_path call path
    have vertex : after.phase.vertex (emit call).graph = finish := by
      rw [phase]
      exact opened_vertex (emit call).graph finish
    have terminalGraph : (emit call).graph.system.Terminal finish :=
      ((emit call).meaning.terminal_iff (emit_outgoing_complete call) finish).mpr
        (represented.symm ▸ packet_terminal call packet)
    have done : after.phase = .done finish := by
      simpa [opened, (emit call).graph.terminal_iff_outgoing_nil finish |>.mp terminalGraph] using phase
    have terminal := (Minerva.Process.Scoped.CoordinationGraph.terminal_iff
      (emit call).graph after available).mpr ⟨finish, done⟩
    refine ⟨_, after, run, terminal, ?_, ?_⟩
    · rw [vertex, represented]
      exact packet
    · rw [realization_length]
      have count := (path_prefix call path).bounds call |>.1
      have length := congrArg List.length mapped
      simp only [List.length_map] at length
      omega
  · rintro ⟨word, after, _, _, packet, _⟩
    rw [← evaluate_eq_generated]
    exact actual_return call (emit_actual call (after.phase.vertex (emit call).graph)) packet

/-- Reached admitted terminal reductions recover the canonical run and exact accounting. -/
theorem admitted_terminal_run {places : ℕ}
    {tokens : MinervaOrder.PetriNet.Net (Fin places) Std.Usize}
    (source : Petri.AffineSupport.ValidState tokens) (request : Petri.AffineSupport.Request) (commit nextCommit : Bool)
    {word : List Minerva.Process.Scoped.Action} {next : Minerva.Process.Scoped.State}
    (path : Minerva.Process.Scoped.system.Path word
      (program (callOf source request commit nextCommit)).initial next)
    (terminal : Minerva.Process.Scoped.system.Terminal next) :
    ∃ (after : Configuration (emit (callOf source request commit nextCommit)).vertices
        (emit (callOf source request commit nextCommit)).edges)
      (run : Petri.AffineCaller.Run source request commit nextCommit),
      next = state (emit (callOf source request commit nextCommit)).graph after ∧
      Available (emit (callOf source request commit nextCommit)).graph after ∧
      returnedPacket (callOf source request commit nextCommit)
        ((emit (callOf source request commit nextCommit)).meaning.endpoint
          (after.phase.vertex (emit (callOf source request commit nextCommit)).graph)) =
        some (run.target.owner, run.record) ∧
      run.execution.attempts = attemptCount (observe (callOf source request commit nextCommit) word) ∧
      run.execution.labels.length = commitCount (observe (callOf source request commit nextCommit) word) := by
  let call := callOf source request commit nextCommit
  obtain ⟨after, same, available, projected, _, _⟩ := project_reduction_path call path
  have rawTerminal : Minerva.Process.Scoped.system.Terminal (state (emit call).graph after) := same ▸ terminal
  have graphTerminal := terminal_vertex (emit call).graph available rawTerminal
  have semanticTerminal := ((emit call).meaning.terminal_iff (emit_outgoing_complete call) _).mp graphTerminal
  obtain ⟨owner, result, packet⟩ :=
    (admitted_terminal_iff_packet source request commit nextCommit projected).mp semanticTerminal
  obtain ⟨run, sameOwner, sameRecord, attempts, commits⟩ :=
    completed_run source request commit nextCommit projected packet
  refine ⟨after, run, same, available, ?_, attempts, commits⟩
  simpa only [sameOwner, sameRecord] using packet

end Minerva.Verification.PetriAffinePassage.Scoped

/-- info: 'Minerva.Verification.PetriAffinePassage.Scoped.Emission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Scoped.Emission

/-- info: 'Minerva.Verification.PetriAffinePassage.Scoped.Emission.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Scoped.Emission.mk

/-- info: 'Minerva.Verification.PetriAffinePassage.Scoped.Emission.vertices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Scoped.Emission.vertices

/-- info: 'Minerva.Verification.PetriAffinePassage.Scoped.Emission.edges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Scoped.Emission.edges

/-- info: 'Minerva.Verification.PetriAffinePassage.Scoped.Emission.graph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Scoped.Emission.graph

/-- info: 'Minerva.Verification.PetriAffinePassage.Scoped.Emission.meaning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Scoped.Emission.meaning

/-- info: 'Minerva.Verification.PetriAffinePassage.Scoped.Emission.initialMeaning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Scoped.Emission.initialMeaning

/-- info: 'Minerva.Verification.PetriAffinePassage.Scoped.Emission.bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Scoped.Emission.bounds

/-- info: 'Minerva.Verification.PetriAffinePassage.Scoped.Emission.prefixes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Scoped.Emission.prefixes

/-- info: 'Minerva.Verification.PetriAffinePassage.Scoped.emit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Scoped.emit

/-- info: 'Minerva.Verification.PetriAffinePassage.Scoped.emit_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Scoped.emit_initial

/-- info: 'Minerva.Verification.PetriAffinePassage.Scoped.emit_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Scoped.emit_bounds

/-- info: 'Minerva.Verification.PetriAffinePassage.Scoped.emit_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Scoped.emit_prefix

/-- info: 'Minerva.Verification.PetriAffinePassage.Scoped.emit_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Scoped.emit_actual

/-- info: 'Minerva.Verification.PetriAffinePassage.Scoped.emit_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Scoped.emit_sound

/-- info: 'Minerva.Verification.PetriAffinePassage.Scoped.emit_outgoing_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Scoped.emit_outgoing_complete

/-- info: 'Minerva.Verification.PetriAffinePassage.Scoped.emit_no_packet_of_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Scoped.emit_no_packet_of_failure

/-- info: 'Minerva.Verification.PetriAffinePassage.Scoped.emit_no_packet_of_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Scoped.emit_no_packet_of_divergence

/-- info: 'Minerva.Verification.PetriAffinePassage.Scoped.program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Scoped.program

/-- info: 'Minerva.Verification.PetriAffinePassage.Scoped.observe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Scoped.observe

/-- info: 'Minerva.Verification.PetriAffinePassage.Scoped.project_reduction_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Scoped.project_reduction_path

/-- info: 'Minerva.Verification.PetriAffinePassage.Scoped.realize_protocol_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Scoped.realize_protocol_path

/-- info: 'Minerva.Verification.PetriAffinePassage.Scoped.caller_return_iff_terminal_realization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Scoped.caller_return_iff_terminal_realization

/-- info: 'Minerva.Verification.PetriAffinePassage.Scoped.admitted_terminal_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Scoped.admitted_terminal_run
