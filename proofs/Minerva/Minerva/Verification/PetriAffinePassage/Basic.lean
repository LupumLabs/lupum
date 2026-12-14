import Petri.AffineCaller
import Minerva.Process.Passage.Basic

/-!
Actual affine replies determine accepted passage and the dependent tail.
Pending is modeled call entry. Edges summarize normal-return equations;
no native chronology or custody is inferred.
-/

namespace Minerva.Verification.PetriAffinePassage

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open MinervaOrder.Spine
open Petri.AffineSupport

abbrev Owner := Petri.Execution.State
abbrev Reply := core.result.Result affine.AffineContent Stop × Owner
abbrev Payload := affine.AffineContent × Owner

structure Call where
  owner : Owner
  request : hybrid.AffineRequest
  commit : Bool
  nextCommit : Bool

structure Selection where
  source : affine.AffineContent
  numerator : Std.U64
  result : core.result.Result affine.AffineDuration affine.AffineDurationError

def selectActual (owner : Owner) : Result Selection := do
  let source ← execution.PetriExecution.local owner
  let denominator ← affine.AffineContent.denominator source
  let oldNumerator ← affine.AffineContent.numerator source
  let numerator ← denominator - oldNumerator
  let result ← affine.AffineDuration.new numerator denominator
  ok ⟨source, numerator, result⟩

inductive FirstState where
  | pending
  | returned (reply : Reply)

inductive FirstStep (call : Call) : FirstState → Reply → FirstState → Prop
  | returned (reply : Reply)
      (actual : Petri.AffineResult.normalize
        (hybrid.execute call.owner call.request call.commit) = ok reply) :
      FirstStep call .pending reply (.returned reply)

def firstSystem (call : Call) : LTS FirstState Reply := ⟨FirstStep call⟩

def accept : FirstState → Option Payload
  | .returned (.Ok retired, owner) => some (retired, owner)
  | _ => none

inductive TailState where
  | selecting (payload : Payload)
  | awaiting (payload : Payload) (source : affine.AffineContent)
      (numerator : Std.U64) (duration : affine.AffineDuration)
  | returned (payload : Payload) (owner : Owner) (outcome : hybrid.contact.Outcome)

inductive TailLabel where
  | selection (selected : Selection)
  | attempt (reply : Reply)

inductive TailStep (nextCommit : Bool) : TailState → TailLabel → TailState → Prop
  | refused (payload : Payload) (source : affine.AffineContent) (numerator : Std.U64)
      (error : affine.AffineDurationError)
      (actual : selectActual payload.2 = ok ⟨source, numerator, .Err error⟩) :
      TailStep nextCommit (.selecting payload) (.selection ⟨source, numerator, .Err error⟩)
        (.returned payload payload.2 (.SelectionRefused payload.1 source error))
  | selected (payload : Payload) (source : affine.AffineContent) (numerator : Std.U64)
      (duration : affine.AffineDuration)
      (actual : selectActual payload.2 = ok ⟨source, numerator, .Ok duration⟩) :
      TailStep nextCommit (.selecting payload) (.selection ⟨source, numerator, .Ok duration⟩)
        (.awaiting payload source numerator duration)
  | attempted (payload : Payload) (source : affine.AffineContent) (numerator : Std.U64)
      (duration : affine.AffineDuration) (reply : Reply)
      (actual : Petri.AffineResult.normalize
        (hybrid.execute payload.2 (.Delay duration) nextCommit) = ok reply) :
      TailStep nextCommit (.awaiting payload source numerator duration) (.attempt reply)
        (.returned payload reply.2
          (.Selected payload.1 source numerator duration (Petri.AffineResult.handoff reply.1)))

def tailSystem (call : Call) : LTS TailState TailLabel := ⟨TailStep call.nextCommit⟩
def receive (payload : Payload) : TailState := .selecting payload

abbrev ProtocolState := Minerva.Process.Passage.State FirstState Payload TailState
abbrev ProtocolLabel := Minerva.Process.Passage.Label Reply TailLabel

def protocol (call : Call) : LTS ProtocolState ProtocolLabel :=
  Minerva.Process.Passage.system (firstSystem call) (tailSystem call) accept receive

def initial : ProtocolState := .upstream .pending

def record (call : Call) (outcome : hybrid.contact.Outcome) : hybrid.contact.Record :=
  ⟨call.request, call.commit, call.nextCommit, outcome⟩

def returnedPacket (call : Call) : ProtocolState → Option (Owner × hybrid.contact.Record)
  | .upstream (.returned (.Err reason, owner)) =>
      some (owner, record call (Petri.AffineCaller.stoppedOutcome reason))
  | .downstream _ _ (.returned _ owner outcome) => some (owner, record call outcome)
  | _ => none

def tailAssociated (nextCommit : Bool) (payload : Payload) : TailState → Prop
  | .selecting actual => actual = payload
  | .awaiting actual source numerator duration => actual = payload ∧
      selectActual payload.2 = ok ⟨source, numerator, .Ok duration⟩
  | .returned actual owner outcome => actual = payload ∧
      ((∃ source numerator error,
          selectActual payload.2 = ok ⟨source, numerator, .Err error⟩ ∧
          owner = payload.2 ∧ outcome = .SelectionRefused payload.1 source error) ∨
        ∃ source numerator duration reply,
          selectActual payload.2 = ok ⟨source, numerator, .Ok duration⟩ ∧
          Petri.AffineResult.normalize
            (hybrid.execute payload.2 (.Delay duration) nextCommit) = ok (reply, owner) ∧
          outcome = .Selected payload.1 source numerator duration (Petri.AffineResult.handoff reply))

def actualPrefix (call : Call) : ProtocolState → Prop
  | .upstream .pending => True
  | .upstream (.returned reply) => Petri.AffineResult.normalize
      (hybrid.execute call.owner call.request call.commit) = ok reply
  | .downstream sender payload tail =>
      sender = .returned (.Ok payload.1, payload.2) ∧
      Petri.AffineResult.normalize (hybrid.execute call.owner call.request call.commit) =
        ok (.Ok payload.1, payload.2) ∧ tailAssociated call.nextCommit payload tail

def tailEvaluate (nextCommit : Bool) (retired : affine.AffineContent) (middle : Owner) :
    Result (Owner × hybrid.contact.Outcome) := do
  let selected ← selectActual middle
  match selected.result with
  | .Err error => ok (middle, .SelectionRefused retired selected.source error)
  | .Ok duration =>
      let (owner, handoff) ← hybrid.execute middle (.Delay duration) nextCommit
      ok (owner, .Selected retired selected.source selected.numerator duration handoff)

def evaluate (call : Call) : Result (Owner × hybrid.contact.Record) := do
  let (reply, middle) ← Petri.AffineResult.normalize
    (hybrid.execute call.owner call.request call.commit)
  match reply with
  | .Err reason => ok (middle, record call (Petri.AffineCaller.stoppedOutcome reason))
  | .Ok retired =>
      let (owner, outcome) ← tailEvaluate call.nextCommit retired middle
      ok (owner, record call outcome)

theorem evaluate_eq_generated (call : Call) :
    evaluate call = hybrid.contact.execute call.owner call.request call.commit call.nextCommit := by
  unfold evaluate
  cases first : hybrid.execute call.owner call.request call.commit with
  | fail error => simp only [Petri.AffineResult.normalize, bind_tc_fail, hybrid.contact.execute, first]
  | div => simp only [Petri.AffineResult.normalize, bind_tc_div, hybrid.contact.execute, first]
  | ok pair =>
      rcases pair with ⟨middle, handoff⟩
      cases handoff with
      | Refused error | Cancelled =>
          simp only [Petri.AffineResult.normalize, Petri.AffineResult.outcome,
            bind_tc_ok, uncurry_apply_pair, record, Petri.AffineCaller.stoppedOutcome,
            hybrid.contact.execute, first]
      | Committed retired =>
          simp only [Petri.AffineResult.normalize, Petri.AffineResult.outcome, bind_tc_ok,
            uncurry_apply_pair, tailEvaluate, selectActual, hybrid.contact.execute, first,
            execution.PetriExecution.local, affine.AffineContent.denominator,
            affine.AffineContent.numerator, affine.rational.Positive.get]
          cases subtracted : middle.state.«local».fraction.denominator -
              middle.state.«local».fraction.numerator with
          | fail error => rfl
          | div => rfl
          | ok numerator =>
              simp only [bind_tc_ok]
              cases constructed : affine.AffineDuration.new numerator
                  middle.state.«local».fraction.denominator with
              | fail error => rfl
              | div => rfl
              | ok result =>
                  cases result with
                  | Err error => rfl
                  | Ok duration =>
                      simp only [bind_tc_ok]
                      cases second : hybrid.execute middle (.Delay duration) call.nextCommit with
                      | fail error => simp only [bind_tc_fail]
                      | div => simp only [bind_tc_div]
                      | ok pair => rcases pair with ⟨owner, handoff⟩; rfl

theorem initial_actual (call : Call) : actualPrefix call initial := trivial

theorem actual_step (call : Call) {before after : ProtocolState} {event : ProtocolLabel}
    (prior : actualPrefix call before) (step : (protocol call).step before event after) :
    actualPrefix call after := by
  cases step with
  | upstream first =>
      cases first with
      | returned reply actual => exact actual
  | @handoff sender payload terminal accepted =>
      cases sender with
      | pending => simp [accept] at accepted
      | returned reply =>
          rcases reply with ⟨row, owner⟩
          cases row with
          | Err reason => simp [accept] at accepted
          | Ok retired =>
              have same : (retired, owner) = payload := Option.some.inj accepted
              subst payload
              exact ⟨rfl, prior, rfl⟩
  | downstream tail =>
      rcases prior with ⟨sender, actual, associated⟩
      refine ⟨sender, actual, ?_⟩
      cases tail with
      | refused payload source numerator error selected =>
          change payload = _ at associated
          subst payload
          exact ⟨rfl, Or.inl ⟨source, numerator, error, selected, rfl, rfl⟩⟩
      | selected payload source numerator duration selected =>
          change payload = _ at associated
          subst payload
          exact ⟨rfl, selected⟩
      | attempted payload source numerator duration reply attempted =>
          rcases associated with ⟨same, selected⟩
          subst payload
          exact ⟨rfl, Or.inr ⟨source, numerator, duration, reply.1, selected, attempted, rfl⟩⟩

theorem path_actual (call : Call) {word : List ProtocolLabel} {state : ProtocolState}
    (path : (protocol call).Path word initial state) : actualPrefix call state := by
  have preserve : ∀ {before after : ProtocolState} {word : List ProtocolLabel},
      (protocol call).Path word before after → actualPrefix call before → actualPrefix call after := by
    intro before after word path
    induction path with
    | nil => exact id
    | cons first rest ih => exact fun prior => ih (actual_step call prior first)
  exact preserve path (initial_actual call)

/-- Exact source-derived prefixes, independently of any final caller witness. -/
inductive Prefix (call : Call) : List ProtocolLabel → ProtocolState → Prop
  | empty : Prefix call [] initial
  | first (reply : Reply)
      (actual : Petri.AffineResult.normalize
        (hybrid.execute call.owner call.request call.commit) = ok reply) :
      Prefix call [.upstream reply] (.upstream (.returned reply))
  | accepted (retired : affine.AffineContent) (middle : Owner)
      (actual : Petri.AffineResult.normalize
        (hybrid.execute call.owner call.request call.commit) = ok (.Ok retired, middle)) :
      Prefix call [.upstream (.Ok retired, middle), .handoff]
        (.downstream (.returned (.Ok retired, middle)) (retired, middle)
          (.selecting (retired, middle)))
  | refused (retired : affine.AffineContent) (middle : Owner)
      (source : affine.AffineContent) (numerator : Std.U64) (error : affine.AffineDurationError)
      (actual : Petri.AffineResult.normalize
        (hybrid.execute call.owner call.request call.commit) = ok (.Ok retired, middle))
      (selected : selectActual middle = ok ⟨source, numerator, .Err error⟩) :
      Prefix call [.upstream (.Ok retired, middle), .handoff,
          .downstream (.selection ⟨source, numerator, .Err error⟩)]
        (.downstream (.returned (.Ok retired, middle)) (retired, middle)
          (.returned (retired, middle) middle (.SelectionRefused retired source error)))
  | selected (retired : affine.AffineContent) (middle : Owner)
      (source : affine.AffineContent) (numerator : Std.U64) (duration : affine.AffineDuration)
      (actual : Petri.AffineResult.normalize
        (hybrid.execute call.owner call.request call.commit) = ok (.Ok retired, middle))
      (selected : selectActual middle = ok ⟨source, numerator, .Ok duration⟩) :
      Prefix call [.upstream (.Ok retired, middle), .handoff,
          .downstream (.selection ⟨source, numerator, .Ok duration⟩)]
        (.downstream (.returned (.Ok retired, middle)) (retired, middle)
          (.awaiting (retired, middle) source numerator duration))
  | second (retired : affine.AffineContent) (middle : Owner)
      (source : affine.AffineContent) (numerator : Std.U64) (duration : affine.AffineDuration)
      (reply : Reply)
      (actual : Petri.AffineResult.normalize
        (hybrid.execute call.owner call.request call.commit) = ok (.Ok retired, middle))
      (selected : selectActual middle = ok ⟨source, numerator, .Ok duration⟩)
      (attempted : Petri.AffineResult.normalize
        (hybrid.execute middle (.Delay duration) call.nextCommit) = ok reply) :
      Prefix call [.upstream (.Ok retired, middle), .handoff,
          .downstream (.selection ⟨source, numerator, .Ok duration⟩), .downstream (.attempt reply)]
        (.downstream (.returned (.Ok retired, middle)) (retired, middle)
          (.returned (retired, middle) reply.2
            (.Selected retired source numerator duration (Petri.AffineResult.handoff reply.1))))

theorem first_returned_terminal (call : Call) (reply : Reply) :
    (firstSystem call).Terminal (.returned reply) := by
  intro event after step
  cases step

theorem tail_returned_terminal (call : Call) (payload : Payload) (owner : Owner)
    (outcome : hybrid.contact.Outcome) :
    (tailSystem call).Terminal (.returned payload owner outcome) := by
  intro event after step
  cases step

theorem Prefix.step (call : Call) {word : List ProtocolLabel} {before after : ProtocolState}
    {event : ProtocolLabel} (prior : Prefix call word before)
    (step : (protocol call).step before event after) : Prefix call (word ++ [event]) after := by
  cases prior with
  | empty =>
      cases step with
      | upstream first =>
          cases first with
          | returned reply actual => exact .first _ actual
      | handoff _ accepted => simp [accept] at accepted
  | first reply actual =>
      cases step with
      | upstream first => cases first
      | handoff _ accepted =>
          rcases reply with ⟨row, middle⟩
          cases row with
          | Err reason => simp [accept] at accepted
          | Ok retired =>
              have same : (retired, middle) = _ := Option.some.inj accepted
              subst_vars
              exact .accepted retired middle actual
  | accepted retired middle actual =>
      cases step with
      | downstream tail =>
          cases tail with
          | refused payload source numerator error selected =>
              exact .refused retired middle source numerator error actual selected
          | selected payload source numerator duration selected =>
              exact .selected retired middle source numerator duration actual selected
  | refused retired middle source numerator error actual selected =>
      cases step with
      | downstream tail => cases tail
  | selected retired middle source numerator duration actual selected =>
      cases step with
      | downstream tail =>
          cases tail with
          | attempted payload source numerator duration reply attempted =>
              exact .second retired middle source numerator duration reply actual selected attempted
  | second retired middle source numerator duration reply actual selected attempted =>
      cases step with
      | downstream tail => cases tail

theorem Prefix.extend (call : Call) {suffix : List ProtocolLabel} {before after : ProtocolState}
    (path : (protocol call).Path suffix before after) :
    ∀ word, Prefix call word before → Prefix call (word ++ suffix) after := by
  induction path with
  | nil state => intro word prior; simpa only [List.append_nil] using prior
  | cons first rest ih =>
      intro word prior
      simpa only [List.append_assoc, List.singleton_append] using
        ih (word ++ [_]) (prior.step call first)

theorem path_prefix (call : Call) {word : List ProtocolLabel} {state : ProtocolState}
    (path : (protocol call).Path word initial state) : Prefix call word state := by
  simpa only [List.nil_append] using Prefix.extend call path [] (.empty)

theorem first_path (call : Call) (reply : Reply)
    (actual : Petri.AffineResult.normalize
      (hybrid.execute call.owner call.request call.commit) = ok reply) :
    (protocol call).Path [.upstream reply] initial (.upstream (.returned reply)) :=
  .cons (.upstream (.returned reply actual)) (.nil _)

theorem Prefix.path (call : Call) {word : List ProtocolLabel} {state : ProtocolState}
    (classification : Prefix call word state) : (protocol call).Path word initial state := by
  cases classification with
  | empty => exact .nil _
  | first reply actual => exact first_path call reply actual
  | accepted retired middle actual =>
      exact (first_path call _ actual).snoc
        (.handoff (first_returned_terminal call _) rfl)
  | refused retired middle source numerator error actual selected =>
      exact ((first_path call _ actual).snoc
        (.handoff (first_returned_terminal call _) rfl)).snoc
        (.downstream (.refused _ source numerator error selected))
  | selected retired middle source numerator duration actual selected =>
      exact ((first_path call _ actual).snoc
        (.handoff (first_returned_terminal call _) rfl)).snoc
        (.downstream (.selected _ source numerator duration selected))
  | second retired middle source numerator duration reply actual selected attempted =>
      exact (((first_path call _ actual).snoc
        (.handoff (first_returned_terminal call _) rfl)).snoc
        (.downstream (.selected _ source numerator duration selected))).snoc
        (.downstream (.attempted _ source numerator duration reply attempted))

theorem prefix_iff (call : Call) (word : List ProtocolLabel) (state : ProtocolState) :
    Prefix call word state ↔ (protocol call).Path word initial state :=
  ⟨Prefix.path call, path_prefix call⟩

def attemptCount : List ProtocolLabel → ℕ
  | [] => 0
  | .upstream _ :: rest => 1 + attemptCount rest
  | .downstream (.attempt _) :: rest => 1 + attemptCount rest
  | _ :: rest => attemptCount rest

theorem Prefix.bounds (call : Call) {word : List ProtocolLabel} {state : ProtocolState}
    (classification : Prefix call word state) : word.length ≤ 4 ∧ attemptCount word ≤ 2 := by
  cases classification <;> simp [attemptCount]

theorem normalized_return {result : Result (Owner × hybrid.Handoff)} {reply : Reply}
    (actual : Petri.AffineResult.normalize result = ok reply) :
    result = ok (reply.2, Petri.AffineResult.handoff reply.1) := by
  have restored := congrArg Petri.AffineResult.restore actual
  rw [Petri.AffineResult.restore_normalize] at restored
  exact restored

/-- Packet observation alone is insufficient: the source invariant is required. -/
theorem actual_return (call : Call) {state : ProtocolState} {owner : Owner}
    {result : hybrid.contact.Record} (actual : actualPrefix call state)
    (packet : returnedPacket call state = some (owner, result)) :
    evaluate call = ok (owner, result) := by
  cases state with
  | upstream sender =>
      cases sender with
      | pending => cases packet
      | returned reply =>
          rcases reply with ⟨row, middle⟩
          cases row with
          | Ok retired => cases packet
          | Err reason =>
              have same : (middle, record call (Petri.AffineCaller.stoppedOutcome reason)) =
                  (owner, result) := Option.some.inj packet
              cases same
              change Petri.AffineResult.normalize
                (hybrid.execute call.owner call.request call.commit) = ok (.Err reason, owner) at actual
              simp only [evaluate, actual, bind_tc_ok, uncurry_apply_pair]
  | downstream sender payload tail =>
      cases tail with
      | selecting payload => cases packet
      | awaiting payload source numerator duration => cases packet
      | returned actualPayload target outcome =>
          have same : (target, record call outcome) = (owner, result) := Option.some.inj packet
          cases same
          rcases actual with ⟨sender, first, associated⟩
          rcases associated with ⟨samePayload, refused | selected⟩
          · rcases refused with ⟨source, numerator, error, selection, sameOwner, sameOutcome⟩
            subst owner outcome
            simp only [evaluate, first, bind_tc_ok, uncurry_apply_pair, tailEvaluate, selection]
          · rcases selected with ⟨source, numerator, duration, row, selection, second, sameOutcome⟩
            subst outcome
            have secondRaw := normalized_return second
            simp only [evaluate, first, bind_tc_ok, uncurry_apply_pair, tailEvaluate, selection, secondRaw]

theorem evaluate_return_prefix (call : Call) {owner : Owner} {result : hybrid.contact.Record}
    (returned : evaluate call = ok (owner, result)) :
    ∃ word state, Prefix call word state ∧ returnedPacket call state = some (owner, result) := by
  cases first : Petri.AffineResult.normalize
      (hybrid.execute call.owner call.request call.commit) with
  | fail error => simp only [evaluate, first, bind_tc_fail] at returned; cases returned
  | div => simp only [evaluate, first, bind_tc_div] at returned; cases returned
  | ok pair =>
      rcases pair with ⟨row, middle⟩
      cases row with
      | Err reason =>
          simp only [evaluate, first, bind_tc_ok, uncurry_apply_pair] at returned
          cases returned
          exact ⟨_, _, .first (.Err reason, owner) first, rfl⟩
      | Ok retired =>
          simp only [evaluate, first, bind_tc_ok, uncurry_apply_pair, tailEvaluate] at returned
          cases selection : selectActual middle with
          | fail error => simp only [selection, bind_tc_fail] at returned; cases returned
          | div => simp only [selection, bind_tc_div] at returned; cases returned
          | ok selected =>
              rcases selected with ⟨source, numerator, row⟩
              cases row with
              | Err error =>
                  simp only [selection, bind_tc_ok, uncurry_apply_pair] at returned
                  cases returned
                  exact ⟨_, _, .refused retired owner source numerator error first selection, rfl⟩
              | Ok duration =>
                  simp only [selection, bind_tc_ok] at returned
                  cases second : hybrid.execute middle (.Delay duration) call.nextCommit with
                  | fail error => simp only [second, bind_tc_fail] at returned; cases returned
                  | div => simp only [second, bind_tc_div] at returned; cases returned
                  | ok pair =>
                      rcases pair with ⟨target, handoff⟩
                      simp only [second, bind_tc_ok, uncurry_apply_pair] at returned
                      cases returned
                      refine ⟨_, _, .second retired middle source numerator duration
                        (Petri.AffineResult.outcome handoff, owner) first selection ?_, ?_⟩
                      · simp only [second, Petri.AffineResult.normalize]
                      · simp only [returnedPacket, Petri.AffineResult.handoff_outcome]

/-- Exact generated return is equivalent to a complete accepted-passage return. -/
theorem caller_return_iff (call : Call) (owner : Owner) (result : hybrid.contact.Record) :
    hybrid.contact.execute call.owner call.request call.commit call.nextCommit = ok (owner, result) ↔
      ∃ word state, (protocol call).Path word initial state ∧
        returnedPacket call state = some (owner, result) := by
  rw [← evaluate_eq_generated]
  constructor
  · intro returned
    obtain ⟨word, state, classification, packet⟩ := evaluate_return_prefix call returned
    exact ⟨word, state, classification.path call, packet⟩
  · rintro ⟨word, state, path, packet⟩
    exact actual_return call (path_actual call path) packet

theorem packet_terminal (call : Call) {state : ProtocolState} {owner : Owner}
    {result : hybrid.contact.Record} (packet : returnedPacket call state = some (owner, result)) :
    (protocol call).Terminal state := by
  cases state with
  | upstream sender =>
      cases sender with
      | pending => cases packet
      | returned reply =>
          rcases reply with ⟨row, middle⟩
          cases row with
          | Ok retired => cases packet
          | Err reason =>
              exact (Minerva.Process.Passage.upstream_terminal_iff _).mpr
                ⟨first_returned_terminal call _, rfl⟩
  | downstream sender payload tail =>
      cases tail with
      | selecting payload => cases packet
      | awaiting payload source numerator duration => cases packet
      | returned actualPayload target outcome =>
          exact (Minerva.Process.Passage.downstream_terminal_iff _ _ _).mpr
            (tail_returned_terminal call actualPayload target outcome)

theorem completed_attempts (call : Call) {word : List ProtocolLabel} {state : ProtocolState}
    {owner : Owner} {result : hybrid.contact.Record}
    (path : (protocol call).Path word initial state)
    (packet : returnedPacket call state = some (owner, result)) :
    attemptCount word = Petri.AffineCaller.attempts result := by
  have classification := path_prefix call path
  cases classification with
  | empty => cases packet
  | first reply actual =>
      rcases reply with ⟨row, middle⟩
      cases row with
      | Ok retired => cases packet
      | Err reason =>
          have same : (middle, record call (Petri.AffineCaller.stoppedOutcome reason)) =
              (owner, result) := Option.some.inj packet
          cases same
          cases reason <;> rfl
  | accepted retired middle actual => cases packet
  | refused retired middle source numerator error actual selected =>
      have same : (middle, record call (.SelectionRefused retired source error)) =
          (owner, result) := Option.some.inj packet
      cases same
      rfl
  | selected retired middle source numerator duration actual selected => cases packet
  | second retired middle source numerator duration reply actual selected attempted =>
      have same : (reply.2, record call (.Selected retired source numerator duration
          (Petri.AffineResult.handoff reply.1))) = (owner, result) := Option.some.inj packet
      cases same
      rfl

/-- Counts public commits, including delays, independently of invocation attempts. -/
def commitCount : List ProtocolLabel → ℕ
  | [] => 0
  | .upstream (.Ok _, _) :: rest => 1 + commitCount rest
  | .downstream (.attempt (.Ok _, _)) :: rest => 1 + commitCount rest
  | _ :: rest => commitCount rest

def recordCommits (result : hybrid.contact.Record) : ℕ :=
  match result.outcome with
  | .Selected _ _ _ _ (.Committed _) => 2
  | .Selected .. => 1
  | .SelectionRefused .. => 1
  | _ => 0

theorem Prefix.commit_bound (call : Call) {word : List ProtocolLabel} {state : ProtocolState}
    (classification : Prefix call word state) : commitCount word ≤ attemptCount word := by
  cases classification with
  | empty => rfl
  | first reply actual =>
      rcases reply with ⟨row, owner⟩
      cases row <;> simp [commitCount, attemptCount]
  | accepted | refused | selected => simp [commitCount, attemptCount]
  | second retired middle source numerator duration reply actual selected attempted =>
      rcases reply with ⟨row, owner⟩
      cases row <;> simp [commitCount, attemptCount]

theorem completed_commits (call : Call) {word : List ProtocolLabel} {state : ProtocolState}
    {owner : Owner} {result : hybrid.contact.Record}
    (path : (protocol call).Path word initial state)
    (packet : returnedPacket call state = some (owner, result)) :
    commitCount word = recordCommits result := by
  have classification := path_prefix call path
  cases classification with
  | empty => cases packet
  | first reply actual =>
      rcases reply with ⟨row, middle⟩
      cases row with
      | Ok retired => cases packet
      | Err reason =>
          have same : (middle, record call (Petri.AffineCaller.stoppedOutcome reason)) =
              (owner, result) := Option.some.inj packet
          cases same
          cases reason <;> rfl
  | accepted retired middle actual => cases packet
  | refused retired middle source numerator error actual selected =>
      have same : (middle, record call (.SelectionRefused retired source error)) =
          (owner, result) := Option.some.inj packet
      cases same
      rfl
  | selected retired middle source numerator duration actual selected => cases packet
  | second retired middle source numerator duration reply actual selected attempted =>
      have same : (reply.2, record call (.Selected retired source numerator duration
          (Petri.AffineResult.handoff reply.1))) = (owner, result) := Option.some.inj packet
      cases same
      rcases reply with ⟨row, target⟩
      cases row with
      | Ok retired => rfl
      | Err reason => cases reason <;> rfl

def callOf {places : ℕ} {tokens : MinervaOrder.PetriNet.Net (Fin places) Std.Usize}
    (source : ValidState tokens) (request : Request) (commit nextCommit : Bool) : Call :=
  ⟨source.owner, request.val, commit, nextCommit⟩

theorem run_record_commits {places : ℕ} {tokens : MinervaOrder.PetriNet.Net (Fin places) Std.Usize}
    {source : ValidState tokens} {request : Request} {commit nextCommit : Bool}
    (run : Petri.AffineCaller.Run source request commit nextCommit) :
    run.execution.labels.length = recordCommits run.record := by
  cases run with
  | stopped first =>
      cases reason : first.reason <;>
        simp only [Petri.AffineCaller.Run.execution, Petri.AffineHistory.Execution.labels,
          Petri.AffineHistory.History.labels, List.length_nil, recordCommits,
          Petri.AffineCaller.Run.record, reason, Petri.AffineCaller.stoppedOutcome]
  | atContact first atContact => rfl
  | selected record =>
      cases record with
      | inl returned => rfl
      | inr stopped =>
          change 1 = recordCommits (Petri.AffineCaller.selectedRecord (.inr stopped))
          cases reason : stopped.2.2.reason <;>
            simp only [recordCommits, Petri.AffineCaller.selectedRecord, Petri.AffineContact.handoff,
              reason, Stop.handoff]

/-- A complete passage retains the existing caller witness and its physical projection. -/
theorem completed_run {places : ℕ} {tokens : MinervaOrder.PetriNet.Net (Fin places) Std.Usize}
    (source : ValidState tokens) (request : Request) (commit nextCommit : Bool)
    {word : List ProtocolLabel} {state : ProtocolState} {owner : Owner}
    {result : hybrid.contact.Record}
    (path : (protocol (callOf source request commit nextCommit)).Path word initial state)
    (packet : returnedPacket (callOf source request commit nextCommit) state = some (owner, result)) :
    ∃ run : Petri.AffineCaller.Run source request commit nextCommit,
      run.target.owner = owner ∧ run.record = result ∧
      run.execution.attempts = attemptCount word ∧ run.execution.labels.length = commitCount word := by
  have returned := (caller_return_iff (callOf source request commit nextCommit) owner result).mpr
    ⟨word, state, path, packet⟩
  obtain ⟨run, sameOwner, sameRecord⟩ :=
    Petri.AffineCaller.execute_result source request commit nextCommit owner result returned
  refine ⟨run, sameOwner, sameRecord, ?_, ?_⟩
  · rw [run.attempts, sameRecord, completed_attempts _ path packet]
  · rw [run_record_commits, sameRecord, completed_commits _ path packet]

theorem completed_selection_refusal_zero
    {places : ℕ} {tokens : MinervaOrder.PetriNet.Net (Fin places) Std.Usize}
    (source : ValidState tokens) (request : Request) (commit nextCommit : Bool)
    {word : List ProtocolLabel} {state : ProtocolState} {owner : Owner}
    {result : hybrid.contact.Record} (retired middle : affine.AffineContent)
    (error : affine.AffineDurationError)
    (path : (protocol (callOf source request commit nextCommit)).Path word initial state)
    (packet : returnedPacket (callOf source request commit nextCommit) state = some (owner, result))
    (refused : result.outcome = .SelectionRefused retired middle error) : error = .Zero := by
  obtain ⟨run, sameOwner, sameRecord, attempts, commits⟩ :=
    completed_run source request commit nextCommit path packet
  exact run.selection_refusal_zero retired middle error (sameRecord ▸ refused)

/-- Normality excludes terminal prefixes that merely stop at an outer failure. -/
theorem terminal_packet (call : Call) {word : List ProtocolLabel} {state : ProtocolState}
    {owner : Owner} {result : hybrid.contact.Record}
    (path : (protocol call).Path word initial state) (terminal : (protocol call).Terminal state)
    (returned : evaluate call = ok (owner, result)) :
    returnedPacket call state = some (owner, result) := by
  have classification := path_prefix call path
  cases classification with
  | empty =>
      cases first : Petri.AffineResult.normalize
          (hybrid.execute call.owner call.request call.commit) with
      | fail error => simp only [evaluate, first, bind_tc_fail] at returned; cases returned
      | div => simp only [evaluate, first, bind_tc_div] at returned; cases returned
      | ok reply => exact False.elim (terminal _ _ (.upstream (.returned reply first)))
  | first reply actual =>
      rcases reply with ⟨row, middle⟩
      cases row with
      | Ok retired =>
          exact False.elim (terminal _ _ (.handoff (first_returned_terminal call _) rfl))
      | Err reason =>
          simp only [evaluate, actual, bind_tc_ok, uncurry_apply_pair] at returned
          cases returned
          rfl
  | accepted retired middle actual =>
      simp only [evaluate, actual, bind_tc_ok, uncurry_apply_pair, tailEvaluate] at returned
      cases selection : selectActual middle with
      | fail error => simp only [selection, bind_tc_fail] at returned; cases returned
      | div => simp only [selection, bind_tc_div] at returned; cases returned
      | ok selected =>
          rcases selected with ⟨source, numerator, row⟩
          cases row with
          | Err error =>
              exact False.elim (terminal _ _ (.downstream (.refused _ source numerator error selection)))
          | Ok duration =>
              exact False.elim (terminal _ _ (.downstream (.selected _ source numerator duration selection)))
  | refused retired middle source numerator error actual selection =>
      simp only [evaluate, actual, bind_tc_ok, uncurry_apply_pair, tailEvaluate, selection] at returned
      cases returned
      rfl
  | selected retired middle source numerator duration actual selection =>
      simp only [evaluate, actual, bind_tc_ok, uncurry_apply_pair, tailEvaluate, selection] at returned
      cases second : hybrid.execute middle (.Delay duration) call.nextCommit with
      | fail error => simp only [second, bind_tc_fail] at returned; cases returned
      | div => simp only [second, bind_tc_div] at returned; cases returned
      | ok reply =>
          rcases reply with ⟨target, handoff⟩
          have normalized : Petri.AffineResult.normalize
              (hybrid.execute middle (.Delay duration) call.nextCommit) =
              ok (Petri.AffineResult.outcome handoff, target) := by
            simp only [second, Petri.AffineResult.normalize]
          exact False.elim (terminal _ _
            (.downstream (.attempted _ source numerator duration _ normalized)))
  | second retired middle source numerator duration reply actual selection attempted =>
      have secondRaw := normalized_return attempted
      simp only [evaluate, actual, bind_tc_ok, uncurry_apply_pair, tailEvaluate, selection, secondRaw] at returned
      cases returned
      rfl

/-- Reached terminal states are caller returns for admitted inputs. -/
theorem admitted_terminal_iff_packet
    {places : ℕ} {tokens : MinervaOrder.PetriNet.Net (Fin places) Std.Usize}
    (source : ValidState tokens) (request : Request) (commit nextCommit : Bool)
    {word : List ProtocolLabel} {state : ProtocolState}
    (path : (protocol (callOf source request commit nextCommit)).Path word initial state) :
    (protocol (callOf source request commit nextCommit)).Terminal state ↔
      ∃ owner result, returnedPacket (callOf source request commit nextCommit) state = some (owner, result) := by
  constructor
  · intro terminal
    obtain ⟨run, returned⟩ := Petri.AffineCaller.execute_spec source request commit nextCommit
    have normalized : evaluate (callOf source request commit nextCommit) = ok (run.target.owner, run.record) :=
      (evaluate_eq_generated _).trans returned
    exact ⟨run.target.owner, run.record, terminal_packet _ path terminal normalized⟩
  · rintro ⟨owner, result, packet⟩
    exact packet_terminal _ packet

theorem completed_selected_not_refused
    {places : ℕ} {tokens : MinervaOrder.PetriNet.Net (Fin places) Std.Usize}
    (source : ValidState tokens) (request : Request) (commit nextCommit : Bool)
    {word : List ProtocolLabel} {state : ProtocolState} {owner : Owner}
    {result : hybrid.contact.Record} (retired middle : affine.AffineContent)
    (numerator : Std.U64) (duration : affine.AffineDuration)
    (error : hybrid.AffinePreparationError)
    (path : (protocol (callOf source request commit nextCommit)).Path word initial state)
    (packet : returnedPacket (callOf source request commit nextCommit) state = some (owner, result)) :
    result.outcome ≠ .Selected retired middle numerator duration (.Refused error) := by
  obtain ⟨run, sameOwner, sameRecord, attempts, commits⟩ :=
    completed_run source request commit nextCommit path packet
  intro refused
  rw [← sameRecord] at refused
  cases run with
  | stopped first =>
      cases reason : first.reason <;>
        simp only [Petri.AffineCaller.Run.record, reason, Petri.AffineCaller.stoppedOutcome] at refused
      all_goals cases refused
  | atContact first atContact => cases refused
  | selected execution =>
      cases execution with
      | inl returned => cases refused
      | inr stopped =>
          have cancelled := stopped.cancelled
          simp only [Petri.AffineCaller.Run.record, Petri.AffineCaller.selectedRecord,
            Petri.AffineContact.handoff, cancelled, Stop.handoff] at refused
          cases refused

/-- Existing selection witnesses supply the actual dependent-tail equation. -/
theorem selection_actual
    {places : ℕ} {tokens : MinervaOrder.PetriNet.Net (Fin places) Std.Usize}
    {source : ValidState tokens} (selection : ContactSelection source) :
    selectActual source.owner =
      ok ⟨source.owner.state.«local», selection.numerator, .Ok selection.duration⟩ := by
  simp only [selectActual, execution.PetriExecution.local, affine.AffineContent.denominator,
    affine.AffineContent.numerator, affine.rational.Positive.get,
    selection.subtracted, selection.constructed, bind_tc_ok]

end Minerva.Verification.PetriAffinePassage

/-- info: 'Minerva.Verification.PetriAffinePassage.Owner' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Owner

/-- info: 'Minerva.Verification.PetriAffinePassage.Reply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Reply

/-- info: 'Minerva.Verification.PetriAffinePassage.Payload' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Payload

/-- info: 'Minerva.Verification.PetriAffinePassage.Call' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Call

/-- info: 'Minerva.Verification.PetriAffinePassage.Selection' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Selection

/-- info: 'Minerva.Verification.PetriAffinePassage.selectActual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.selectActual

/-- info: 'Minerva.Verification.PetriAffinePassage.FirstState' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.FirstState

/-- info: 'Minerva.Verification.PetriAffinePassage.FirstStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.FirstStep

/-- info: 'Minerva.Verification.PetriAffinePassage.firstSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.firstSystem

/-- info: 'Minerva.Verification.PetriAffinePassage.accept' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.accept

/-- info: 'Minerva.Verification.PetriAffinePassage.TailState' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.TailState

/-- info: 'Minerva.Verification.PetriAffinePassage.TailLabel' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.TailLabel

/-- info: 'Minerva.Verification.PetriAffinePassage.TailStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.TailStep

/-- info: 'Minerva.Verification.PetriAffinePassage.tailSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.tailSystem

/-- info: 'Minerva.Verification.PetriAffinePassage.receive' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.receive

/-- info: 'Minerva.Verification.PetriAffinePassage.ProtocolState' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ProtocolState

/-- info: 'Minerva.Verification.PetriAffinePassage.ProtocolLabel' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ProtocolLabel

/-- info: 'Minerva.Verification.PetriAffinePassage.protocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.protocol

/-- info: 'Minerva.Verification.PetriAffinePassage.initial' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.initial

/-- info: 'Minerva.Verification.PetriAffinePassage.record' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.record

/-- info: 'Minerva.Verification.PetriAffinePassage.returnedPacket' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.returnedPacket

/-- info: 'Minerva.Verification.PetriAffinePassage.tailAssociated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.tailAssociated

/-- info: 'Minerva.Verification.PetriAffinePassage.actualPrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.actualPrefix

/-- info: 'Minerva.Verification.PetriAffinePassage.tailEvaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.tailEvaluate

/-- info: 'Minerva.Verification.PetriAffinePassage.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.evaluate

/-- info: 'Minerva.Verification.PetriAffinePassage.evaluate_eq_generated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.evaluate_eq_generated

/-- info: 'Minerva.Verification.PetriAffinePassage.initial_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.initial_actual

/-- info: 'Minerva.Verification.PetriAffinePassage.actual_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.actual_step

/-- info: 'Minerva.Verification.PetriAffinePassage.path_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.path_actual

/-- info: 'Minerva.Verification.PetriAffinePassage.Prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Prefix

/-- info: 'Minerva.Verification.PetriAffinePassage.first_returned_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.first_returned_terminal

/-- info: 'Minerva.Verification.PetriAffinePassage.tail_returned_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.tail_returned_terminal

/-- info: 'Minerva.Verification.PetriAffinePassage.Prefix.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Prefix.step

/-- info: 'Minerva.Verification.PetriAffinePassage.Prefix.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Prefix.extend

/-- info: 'Minerva.Verification.PetriAffinePassage.path_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.path_prefix

/-- info: 'Minerva.Verification.PetriAffinePassage.first_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.first_path

/-- info: 'Minerva.Verification.PetriAffinePassage.Prefix.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Prefix.path

/-- info: 'Minerva.Verification.PetriAffinePassage.prefix_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.prefix_iff

/-- info: 'Minerva.Verification.PetriAffinePassage.attemptCount' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.attemptCount

/-- info: 'Minerva.Verification.PetriAffinePassage.Prefix.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Prefix.bounds

/-- info: 'Minerva.Verification.PetriAffinePassage.normalized_return' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.normalized_return

/-- info: 'Minerva.Verification.PetriAffinePassage.actual_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.actual_return

/-- info: 'Minerva.Verification.PetriAffinePassage.evaluate_return_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.evaluate_return_prefix

/-- info: 'Minerva.Verification.PetriAffinePassage.caller_return_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.caller_return_iff

/-- info: 'Minerva.Verification.PetriAffinePassage.packet_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.packet_terminal

/-- info: 'Minerva.Verification.PetriAffinePassage.completed_attempts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.completed_attempts

/-- info: 'Minerva.Verification.PetriAffinePassage.commitCount' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.commitCount

/-- info: 'Minerva.Verification.PetriAffinePassage.recordCommits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.recordCommits

/-- info: 'Minerva.Verification.PetriAffinePassage.Prefix.commit_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Prefix.commit_bound

/-- info: 'Minerva.Verification.PetriAffinePassage.completed_commits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.completed_commits

/-- info: 'Minerva.Verification.PetriAffinePassage.callOf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.callOf

/-- info: 'Minerva.Verification.PetriAffinePassage.run_record_commits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.run_record_commits

/-- info: 'Minerva.Verification.PetriAffinePassage.completed_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.completed_run

/-- info: 'Minerva.Verification.PetriAffinePassage.completed_selection_refusal_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.completed_selection_refusal_zero

/-- info: 'Minerva.Verification.PetriAffinePassage.terminal_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.terminal_packet

/-- info: 'Minerva.Verification.PetriAffinePassage.admitted_terminal_iff_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.admitted_terminal_iff_packet

/-- info: 'Minerva.Verification.PetriAffinePassage.completed_selected_not_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.completed_selected_not_refused

/-- info: 'Minerva.Verification.PetriAffinePassage.selection_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.selection_actual

/-- info: 'Minerva.Verification.PetriAffinePassage.Call.mk' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Call.mk

/-- info: 'Minerva.Verification.PetriAffinePassage.Call.owner' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Call.owner

/-- info: 'Minerva.Verification.PetriAffinePassage.Call.request' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Call.request

/-- info: 'Minerva.Verification.PetriAffinePassage.Call.commit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Call.commit

/-- info: 'Minerva.Verification.PetriAffinePassage.Call.nextCommit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Call.nextCommit

/-- info: 'Minerva.Verification.PetriAffinePassage.Selection.mk' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Selection.mk

/-- info: 'Minerva.Verification.PetriAffinePassage.Selection.source' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Selection.source

/-- info: 'Minerva.Verification.PetriAffinePassage.Selection.numerator' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Selection.numerator

/-- info: 'Minerva.Verification.PetriAffinePassage.Selection.result' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Selection.result

/-- info: 'Minerva.Verification.PetriAffinePassage.FirstState.pending' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.FirstState.pending

/-- info: 'Minerva.Verification.PetriAffinePassage.FirstState.returned' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.FirstState.returned

/-- info: 'Minerva.Verification.PetriAffinePassage.FirstStep.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.FirstStep.returned

/-- info: 'Minerva.Verification.PetriAffinePassage.TailState.selecting' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.TailState.selecting

/-- info: 'Minerva.Verification.PetriAffinePassage.TailState.awaiting' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.TailState.awaiting

/-- info: 'Minerva.Verification.PetriAffinePassage.TailState.returned' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.TailState.returned

/-- info: 'Minerva.Verification.PetriAffinePassage.TailLabel.selection' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.TailLabel.selection

/-- info: 'Minerva.Verification.PetriAffinePassage.TailLabel.attempt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.TailLabel.attempt

/-- info: 'Minerva.Verification.PetriAffinePassage.TailStep.refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.TailStep.refused

/-- info: 'Minerva.Verification.PetriAffinePassage.TailStep.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.TailStep.selected

/-- info: 'Minerva.Verification.PetriAffinePassage.TailStep.attempted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.TailStep.attempted

/-- info: 'Minerva.Verification.PetriAffinePassage.Prefix.empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Prefix.empty

/-- info: 'Minerva.Verification.PetriAffinePassage.Prefix.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Prefix.first

/-- info: 'Minerva.Verification.PetriAffinePassage.Prefix.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Prefix.accepted

/-- info: 'Minerva.Verification.PetriAffinePassage.Prefix.refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Prefix.refused

/-- info: 'Minerva.Verification.PetriAffinePassage.Prefix.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Prefix.selected

/-- info: 'Minerva.Verification.PetriAffinePassage.Prefix.second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Prefix.second
