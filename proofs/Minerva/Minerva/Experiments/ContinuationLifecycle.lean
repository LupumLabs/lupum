import MinervaOrder.Spine

set_option autoImplicit false

/-!
# Checked continuation lifecycle

One sequential boundary reserves an issued owner for a scoped call. It derives the
next boundary from the authoritative completion of that call. The two requests use
the same dispatch site. An accepted attempt can borrow and return the same owner,
so visiting the site again need not change any other call or return data.

A cancellation request marks the pending call and keeps its owner reserved. An
acknowledgement requires the mark for that call. Ordinary completions can still
resolve the call after the request.

The initial session and version come from the caller's validated boundary. The authority
predicates are inputs to the model. The at-most-once theorem concerns successive states
of a validated execution. Lean proofs and raw states are copyable.
-/

namespace Minerva.Experiments.ContinuationLifecycle

open MinervaOrder.Spine (LTS)

structure Cursor where
  version : Nat
  session : Nat
  counter : Nat

def Cursor.occurrence (cursor : Cursor) : Nat × Nat := (cursor.session, cursor.counter)

def Cursor.next (cursor : Cursor) : Cursor := { cursor with counter := cursor.counter + 1 }

structure Issuance where
  resource : Nat
  issuer : Nat
  event : Nat

structure Owner where
  issuance : Issuance
  generation : Nat
  credit : UInt32
  components : List UInt32

inductive Request where
  | attempt (quantity : UInt32)
  | retry (minimum : UInt32)

def Request.quantity : Request → UInt32
  | .attempt quantity | .retry quantity => quantity

def Request.acceptedGeneration (request : Request) (generation : Nat) : Nat :=
  match request with
  | .attempt _ => generation
  | .retry _ => generation + 1

inductive Instruction where
  | tryReserve
  | retry (minimum : UInt32)

def Instruction.request : Instruction → Request
  | .tryReserve => .attempt 5
  | .retry minimum => .retry minimum

structure Call where
  cursor : Cursor
  request : Request
  owner : Owner

inductive Refusal where
  | needAtLeast (minimum : UInt32)

inductive TerminalOutcome where
  | finished (grant : UInt32)
  | outerFailed (errorCode : UInt32)
  | cancelled (acknowledgement : UInt32)

inductive Disposition where
  | released
  | escrowed (service : Nat)
  | lost

inductive Return where
  | refused (reason : Refusal) (owner : Owner)
  | accepted (grant : UInt32) (owner : Owner)
  | terminal (outcome : TerminalOutcome) (disposition : Disposition)

/-- The runtime supplies issuance, full completion, and disposition evidence. -/
structure Authority where
  issued : Issuance → Prop
  observed : Call → Return → Prop
  disposed : Call → TerminalOutcome → Disposition → Prop
  unique : ∀ {call first second}, observed call first → observed call second → first = second

inductive CancellationStatus where
  | notRequested
  | requested

def TerminalOutcome.Permitted (outcome : TerminalOutcome) (cancellation : CancellationStatus) : Prop :=
  match outcome with
  | .finished _ | .outerFailed _ => True
  | .cancelled _ => cancellation = .requested

inductive Phase where
  | ready (instruction : Instruction) (owner : Owner)
  | inFlight (request : Request) (transferred : Owner) (cancellation : CancellationStatus)
  | terminal (outcome : TerminalOutcome) (disposition : Disposition)

structure Boundary where
  cursor : Cursor
  phase : Phase

def Boundary.pendingCall : Boundary → Option Call
  | ⟨cursor, .inFlight request transferred _⟩ => some ⟨cursor, request, transferred⟩
  | _ => none

def Boundary.liveOwner : Boundary → Option Owner
  | ⟨_, .ready _ owner⟩ => some owner
  | _ => none

/-- Dispatch agrees with the current policy, builder, and live owner. -/
structure Prepare (authority : Authority) (cursor : Cursor) (instruction : Instruction)
    (live : Owner) (call : Call) : Prop where
  version : call.cursor.version = cursor.version
  occurrence : call.cursor.occurrence = cursor.next.occurrence
  request : call.request = instruction.request
  owner : call.owner = live
  issued : authority.issued call.owner.issuance

structure Returned (authority : Authority) (transferred : Owner) (generation : Nat)
    (returned : Owner) : Prop where
  lineage : returned.issuance = transferred.issuance
  generationMatches : returned.generation = generation
  issued : authority.issued returned.issuance

inductive Advance (authority : Authority) (call : Call) (cancellation : CancellationStatus) :
    Return → Phase → Prop
  | refused {minimum : UInt32} {owner : Owner} (greater : call.request.quantity < minimum)
      (binding : Returned authority call.owner (call.owner.generation + 1) owner) :
      Advance authority call cancellation (.refused (.needAtLeast minimum) owner)
        (.ready (.retry minimum) owner)
  | accepted {grant : UInt32} {owner : Owner}
      (binding : Returned authority call.owner
        (call.request.acceptedGeneration call.owner.generation) owner) :
      Advance authority call cancellation (.accepted grant owner) (.ready .tryReserve owner)
  | terminal {outcome : TerminalOutcome} {disposition : Disposition}
      (permitted : outcome.Permitted cancellation)
      (receipt : authority.disposed call outcome disposition) :
      Advance authority call cancellation (.terminal outcome disposition) (.terminal outcome disposition)

inductive Event where
  | prepare (call : Call)
  | requestCancellation (call : Call)
  | observe (call : Call) (returned : Return)

inductive Step (authority : Authority) : Boundary → Event → Boundary → Prop
  | prepare {cursor : Cursor} {instruction : Instruction} {live : Owner} {call : Call}
      (valid : Prepare authority cursor instruction live call) :
      Step authority ⟨cursor, .ready instruction live⟩ (.prepare call)
        ⟨call.cursor, .inFlight call.request call.owner .notRequested⟩
  | requestCancellation {cursor : Cursor} {request : Request} {transferred : Owner}
      {cancellation : CancellationStatus} :
      Step authority ⟨cursor, .inFlight request transferred cancellation⟩
        (.requestCancellation ⟨cursor, request, transferred⟩)
        ⟨cursor, .inFlight request transferred .requested⟩
  | observe {cursor : Cursor} {request : Request} {transferred : Owner} {report : Call}
      {cancellation : CancellationStatus} {returned : Return} {next : Phase}
      (sameCall : report = ⟨cursor, request, transferred⟩)
      (actual : authority.observed report returned)
      (advance : Advance authority ⟨cursor, request, transferred⟩ cancellation returned next) :
      Step authority ⟨cursor, .inFlight request transferred cancellation⟩
        (.observe report returned) ⟨cursor, next⟩

def system (authority : Authority) : LTS Boundary Event := ⟨Step authority⟩

variable {authority : Authority} {source target : Boundary} {event : Event}
  {report : Call} {returned : Return}

theorem Step.scope_preserved (edge : Step authority source event target) :
    target.cursor.version = source.cursor.version ∧ target.cursor.session = source.cursor.session := by
  cases edge with
  | prepare valid => exact ⟨valid.version, congrArg Prod.fst valid.occurrence⟩
  | requestCancellation | observe => exact ⟨rfl, rfl⟩

theorem Step.prepares_pending (edge : Step authority source (.prepare report) target) :
    target.pendingCall = some report ∧ target.liveOwner = none ∧
      authority.issued report.owner.issuance := by
  cases edge with
  | prepare valid => exact ⟨rfl, rfl, valid.issued⟩

theorem Step.cancellation_stays_pending
    (edge : Step authority source (.requestCancellation report) target) :
    source.pendingCall = some report ∧ target.pendingCall = some report ∧
      target.phase = .inFlight report.request report.owner .requested ∧ target.liveOwner = none := by
  cases edge
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- An acknowledgement consumes the exact pending call with a recorded request. -/
theorem Step.cancellation_requires_request {acknowledgement : UInt32} {disposition : Disposition}
    (edge : Step authority source (.observe report (.terminal (.cancelled acknowledgement) disposition))
      target) :
    source = ⟨report.cursor, .inFlight report.request report.owner .requested⟩ := by
  cases edge with
  | observe sameCall _ advance =>
    cases advance with
    | terminal permitted _ =>
      cases sameCall
      cases permitted
      rfl

theorem Step.observation_checks (edge : Step authority source (.observe report returned) target) :
    source.pendingCall = some report ∧ authority.observed report returned := by
  cases edge with
  | observe sameCall actual _ => cases sameCall; exact ⟨rfl, actual⟩

theorem Step.exact_completion {expected : Return}
    (edge : Step authority source (.observe report returned) target)
    (actual : authority.observed report expected) : returned = expected :=
  authority.unique edge.observation_checks.2 actual

theorem Step.completion_closes (edge : Step authority source (.observe report returned) target) :
    target.cursor = report.cursor ∧ target.pendingCall = none := by
  cases edge with
  | observe sameCall _ advance => cases sameCall; cases advance <;> exact ⟨rfl, rfl⟩

/-- From a boundary without a pending call, acknowledging cancellation requires
an earlier request event for that call. -/
theorem cancellation_follows_request {initial : Boundary} {acknowledgement : UInt32}
    {disposition : Disposition} (noPending : initial.pendingCall = none)
    (path : (system authority).Reach initial source)
    (edge : Step authority source (.observe report (.terminal (.cancelled acknowledgement) disposition))
      target) :
    ∃ prior, (system authority).Reach initial prior ∧
      Step authority prior (.requestCancellation report) source := by
  have requested := edge.cancellation_requires_request
  subst source
  rcases Relation.ReflTransGen.cases_tail path with same | ⟨prior, before, move⟩
  · rw [← same] at noPending
    cases noPending
  · obtain ⟨_, previous⟩ := move
    obtain ⟨_, _, _⟩ := report
    cases previous with
    | requestCancellation => exact ⟨_, before, .requestCancellation⟩
    | observe _ _ advance => cases advance

/-- A new retry instruction comes from the exact refused word and returned binding. -/
theorem Step.retry_from_refusal {cursor : Cursor} {word : UInt32} {owner : Owner}
    (edge : Step authority source event ⟨cursor, .ready (.retry word) owner⟩) :
    ∃ call, event = .observe call (.refused (.needAtLeast word) owner) ∧
      authority.observed call (.refused (.needAtLeast word) owner) := by
  cases edge with
  | observe _ actual advance => cases advance; exact ⟨_, rfl, actual⟩

theorem Step.retry_dispatch_requires_word {word : UInt32}
    (edge : Step authority source (.prepare report) target) (request : report.request = .retry word) :
    ∃ owner, source.phase = .ready (.retry word) owner ∧ report.owner = owner := by
  cases edge with
  | prepare valid =>
    rename_i _ instruction live
    have expected := valid.request.symm.trans request
    cases instruction with
    | tryReserve => cases expected
    | retry minimum => exact ⟨live, congrArg (fun w => Phase.ready (.retry w) live)
        (Request.retry.inj expected), valid.owner⟩

/-- From a fresh instruction, retry dispatch requires a checked refusal in its history. -/
theorem retry_prepares_after_refusal {origin : Cursor} {live : Owner} {ready : Boundary}
    {word : UInt32} (path : (system authority).Reach ⟨origin, .ready .tryReserve live⟩ ready)
    (dispatch : Step authority ready (.prepare report) target) (request : report.request = .retry word) :
    ∃ prior call, (system authority).Reach ⟨origin, .ready .tryReserve live⟩ prior ∧
      Step authority prior (.observe call (.refused (.needAtLeast word) report.owner)) ready := by
  obtain ⟨owner, phase, sameOwner⟩ := dispatch.retry_dispatch_requires_word request
  rcases Relation.ReflTransGen.cases_tail path with initial | ⟨prior, before, move⟩
  · rw [initial] at phase
    cases phase
  · obtain ⟨_, edge⟩ := move
    obtain ⟨_, readyPhase⟩ := ready
    change readyPhase = Phase.ready (.retry word) owner at phase
    cases phase
    obtain ⟨call, exactEvent, _⟩ := Step.retry_from_refusal edge
    rw [exactEvent] at edge
    rw [sameOwner]
    exact ⟨prior, call, before, edge⟩

theorem Step.terminal_closes {outcome : TerminalOutcome} {disposition : Disposition}
    (edge : Step authority source (.observe report (.terminal outcome disposition)) target) :
    authority.disposed report outcome disposition ∧ target.liveOwner = none ∧
      (system authority).Terminal target := by
  cases edge with
  | observe sameCall _ advance =>
    cases advance with
    | terminal _ receipt =>
      cases sameCall
      exact ⟨receipt, rfl, fun _ _ next => by cases next⟩

/-- A closed counter cannot become the counter of a future pending call. -/
def Boundary.closedThrough (boundary : Boundary) (counter : Nat) : Prop :=
  counter ≤ boundary.cursor.counter ∧
    (boundary.pendingCall = none ∨ counter < boundary.cursor.counter)

theorem Step.preserves_closedThrough {counter : Nat} (edge : Step authority source event target)
    (closed : source.closedThrough counter) : target.closedThrough counter := by
  cases edge with
  | prepare valid =>
    have less := Nat.lt_succ_of_le closed.1
    have progressed := Nat.lt_of_lt_of_eq less (congrArg Prod.snd valid.occurrence).symm
    exact ⟨Nat.le_of_lt progressed, .inr progressed⟩
  | requestCancellation => exact closed
  | observe _ _ advance => exact ⟨closed.1, .inl (by cases advance <;> rfl)⟩

/-- Even with an intervening suffix, a checked run cannot complete the occurrence twice. -/
theorem no_second_completion {resume next : Boundary} {againReport : Call} {again : Return}
    (first : Step authority source (.observe report returned) target)
    (suffix : (system authority).Reach target resume)
    (sameOccurrence : againReport.cursor.occurrence = report.cursor.occurrence) :
    ¬ Step authority resume (.observe againReport again) next := by
  obtain ⟨cursor, noPending⟩ := first.completion_closes
  have closed : target.closedThrough report.cursor.counter :=
    ⟨cursor.symm ▸ Nat.le_refl report.cursor.counter, .inl noPending⟩
  have stillClosed : resume.closedThrough report.cursor.counter := by
    induction suffix with
    | refl => exact closed
    | tail _ move ih =>
      obtain ⟨_, edge⟩ := move
      exact Step.preserves_closedThrough edge ih
  intro duplicate
  have pending := duplicate.observation_checks.1
  obtain ⟨_, phase⟩ := resume
  cases phase with
  | ready | terminal => cases pending
  | inFlight =>
    have equal := congrArg (fun call : Call => call.cursor.counter) (Option.some.inj pending)
    have sameCounter := equal.trans (congrArg Prod.snd sameOccurrence)
    rcases stillClosed.2 with impossible | less
    · cases impossible
    · exact Nat.lt_irrefl _ (sameCounter ▸ less)

section Controls

private def root : Issuance := ⟨1, 2, 3⟩
private def replacement : Issuance := { root with event := 4 }
private def owner (generation : Nat) : Owner := ⟨root, generation, 6, [2, 4]⟩
private def cursor (counter : Nat) : Cursor := ⟨7, 8, counter⟩
private def attempt (counter : Nat) : Call := ⟨cursor counter, .attempt 5, owner 0⟩
private def retry : Call := ⟨cursor 2, .retry 9, owner 1⟩
private def refusal : Return := .refused (.needAtLeast 9) (owner 1)
private def initial : Boundary := ⟨cursor 0, .ready .tryReserve (owner 0)⟩
private def pending (call : Call) (cancellation : CancellationStatus := .notRequested) : Boundary :=
  ⟨call.cursor, .inFlight call.request call.owner cancellation⟩
private def afterRefusal : Boundary := ⟨cursor 1, .ready (.retry 9) (owner 1)⟩

private def disposition : TerminalOutcome → Disposition
  | .finished _ | .cancelled _ => .released
  | .outerFailed _ => .escrowed 4

private def fixture (respond : Call → Return) : Authority where
  issued issuance := issuance = root ∨ issuance = replacement
  observed call returned := returned = respond call
  disposed _ outcome receipt := receipt = disposition outcome
  unique first second := first.trans second.symm

private def reservation (retryOutcome : Return) : Authority := fixture fun call =>
  match call.request with
  | .attempt _ => refusal
  | .retry _ => retryOutcome

private theorem through_retry (outcome : Return) :
    (system (reservation outcome)).Path
      [.prepare (attempt 1), .observe (attempt 1) refusal, .prepare retry] initial (pending retry) := by
  exact .cons (.prepare ⟨rfl, rfl, rfl, rfl, .inl rfl⟩)
    (.cons (.observe rfl rfl (.refused (by decide) ⟨rfl, rfl, .inl rfl⟩))
      (.cons (.prepare ⟨rfl, rfl, rfl, rfl, .inl rfl⟩) (.nil _)))

theorem refusal_retry_accepted :
    let accepted := Return.accepted 9 (owner 2)
    (system (reservation accepted)).Path
      [.prepare (attempt 1), .observe (attempt 1) refusal, .prepare retry, .observe retry accepted]
      initial ⟨cursor 2, .ready .tryReserve (owner 2)⟩ :=
  (through_retry _).snoc (.observe rfl rfl (.accepted ⟨rfl, rfl, .inl rfl⟩))

theorem refusal_retry_accepted_after_cancellation :
    let accepted := Return.accepted 9 (owner 2)
    (system (reservation accepted)).Path
      [.prepare (attempt 1), .observe (attempt 1) refusal, .prepare retry,
        .requestCancellation retry, .observe retry accepted]
      initial ⟨cursor 2, .ready .tryReserve (owner 2)⟩ :=
  ((through_retry _).snoc .requestCancellation).snoc
    (.observe rfl rfl (.accepted ⟨rfl, rfl, .inl rfl⟩))

theorem refusal_retry_terminal (outcome : TerminalOutcome) :
    let returned := Return.terminal outcome (disposition outcome)
    let machine := system (reservation returned)
    let reached : Boundary := ⟨cursor 2, .terminal outcome (disposition outcome)⟩
    machine.Path [.prepare (attempt 1), .observe (attempt 1) refusal, .prepare retry,
      .requestCancellation retry, .observe retry returned] initial reached ∧
    machine.Terminal reached ∧ reached.liveOwner = none := by
  have permitted : outcome.Permitted .requested := by
    cases outcome
    · exact True.intro
    · exact True.intro
    · rfl
  have completion : Step (reservation (.terminal outcome (disposition outcome))) (pending retry .requested)
      (.observe retry (.terminal outcome (disposition outcome)))
      ⟨cursor 2, .terminal outcome (disposition outcome)⟩ := .observe rfl rfl (.terminal permitted rfl)
  obtain ⟨_, noOwner, stopped⟩ := completion.terminal_closes
  exact ⟨((through_retry _).snoc .requestCancellation).snoc completion, stopped, noOwner⟩

/-- The authority supplies both the acknowledgement and its disposition. The
pending call still needs a cancellation request. -/
theorem unsolicited_cancellation_acknowledgement_rejected :
    let outcome := TerminalOutcome.cancelled 21
    let returned := Return.terminal outcome .released
    let auth := reservation returned
    (system auth).Path [.prepare (attempt 1), .observe (attempt 1) refusal, .prepare retry]
      initial (pending retry) ∧
    auth.observed retry returned ∧ auth.disposed retry outcome .released ∧
      ∀ reached, ¬ Step auth (pending retry) (.observe retry returned) reached := by
  refine ⟨through_retry _, rfl, rfl, ?_⟩
  intro _ edge
  cases edge.cancellation_requires_request

/-- Both calls and both returns are authoritative in the fixture. The first failed
judgment on replay of the earlier return is equality of the live occurrence. -/
theorem repeated_site_stale_occurrence :
    let accepted := Return.accepted 5 (owner 0)
    let auth := fixture fun _ => accepted
    let first := attempt 1
    let second := attempt 2
    (system auth).Path [.prepare first, .observe first accepted, .prepare second,
      .observe second accepted] initial ⟨cursor 2, .ready .tryReserve (owner 0)⟩ ∧
    first.request = second.request ∧ first.owner = second.owner ∧
    auth.observed first accepted ∧ ∀ reached, ¬ Step auth (pending second) (.observe first accepted) reached := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · exact .cons (.prepare ⟨rfl, rfl, rfl, rfl, .inl rfl⟩)
      (.cons (.observe rfl rfl (.accepted ⟨rfl, rfl, .inl rfl⟩))
        (.cons (.prepare ⟨rfl, rfl, rfl, rfl, .inl rfl⟩)
          (.cons (.observe rfl rfl (.accepted ⟨rfl, rfl, .inl rfl⟩)) (.nil _))))
  · intro _ stale
    have same := congrArg (fun call : Call => call.cursor.counter)
      (Option.some.inj stale.observation_checks.1)
    exact (by decide : (2 : Nat) ≠ 1) same

/-- The replacement passes the authoritative issue and return checks. The first
failure is the issuing event in the returned lineage, with the generation fixed. -/
theorem same_issuer_replacement_rejected :
    let other : Owner := { owner 1 with issuance := replacement }
    let outcome := Return.refused (.needAtLeast 9) other
    let auth := fixture fun _ => outcome
    other.issuance.resource = root.resource ∧ other.issuance.issuer = root.issuer ∧
    other.generation = (owner 1).generation ∧ other.credit = (owner 1).credit ∧
    other.components = (owner 1).components ∧ auth.issued other.issuance ∧
    auth.observed (attempt 1) outcome ∧
      ∀ reached, ¬ Advance auth (attempt 1) .notRequested outcome reached := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, .inr rfl, rfl, ?_⟩
  intro _ advance
  cases advance with
  | refused _ binding =>
    exact (by decide : (4 : Nat) ≠ 3) (congrArg Issuance.event binding.lineage)

theorem wrong_word_rejected (outcome : Return) :
    let wrong := { retry with request := Request.retry 10 }
    ∀ reached, ¬ Step (reservation outcome) afterRefusal (.prepare wrong) reached := by
  intro _ _ invalid
  cases invalid with
  | prepare valid => exact (by decide : (10 : UInt32) ≠ 9) (Request.retry.inj valid.request)

theorem stale_generation_rejected (outcome : Return) :
    let stale := { retry with owner := owner 0 }
    ∀ reached, ¬ Step (reservation outcome) afterRefusal (.prepare stale) reached := by
  intro _ _ invalid
  cases invalid with
  | prepare valid => exact (by decide : (0 : Nat) ≠ 1) (congrArg Owner.generation valid.owner)

theorem wrong_version_rejected (outcome : Return) :
    let stale := { attempt 1 with cursor := { cursor 1 with version := 6 } }
    ∀ reached, ¬ Step (reservation outcome) initial (.prepare stale) reached := by
  intro _ _ invalid
  cases invalid with
  | prepare valid => exact (by decide : (6 : Nat) ≠ 7) valid.version

theorem missing_disposition_rejected :
    let reported := Return.terminal (.outerFailed 20) .released
    let auth := reservation reported
    auth.observed retry reported ∧
      ∀ reached, ¬ Step auth (pending retry) (.observe retry reported) reached := by
  refine ⟨rfl, ?_⟩
  intro _ edge
  have disposed := edge.terminal_closes.1
  cases disposed

end Controls

end Minerva.Experiments.ContinuationLifecycle

/-- info: 'Minerva.Experiments.ContinuationLifecycle.Step.scope_preserved' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.ContinuationLifecycle.Step.scope_preserved
/-- info: 'Minerva.Experiments.ContinuationLifecycle.Step.prepares_pending' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.ContinuationLifecycle.Step.prepares_pending
/-- info: 'Minerva.Experiments.ContinuationLifecycle.Step.cancellation_stays_pending' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.ContinuationLifecycle.Step.cancellation_stays_pending
/-- info: 'Minerva.Experiments.ContinuationLifecycle.Step.cancellation_requires_request' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.ContinuationLifecycle.Step.cancellation_requires_request
/-- info: 'Minerva.Experiments.ContinuationLifecycle.Step.exact_completion' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.ContinuationLifecycle.Step.exact_completion
/-- info: 'Minerva.Experiments.ContinuationLifecycle.Step.completion_closes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.ContinuationLifecycle.Step.completion_closes
/-- info: 'Minerva.Experiments.ContinuationLifecycle.cancellation_follows_request' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.ContinuationLifecycle.cancellation_follows_request
/-- info: 'Minerva.Experiments.ContinuationLifecycle.retry_prepares_after_refusal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.ContinuationLifecycle.retry_prepares_after_refusal
/-- info: 'Minerva.Experiments.ContinuationLifecycle.Step.terminal_closes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.ContinuationLifecycle.Step.terminal_closes
/-- info: 'Minerva.Experiments.ContinuationLifecycle.no_second_completion' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.ContinuationLifecycle.no_second_completion

/-- info: 'Minerva.Experiments.ContinuationLifecycle.refusal_retry_accepted' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.ContinuationLifecycle.refusal_retry_accepted
/-- info: 'Minerva.Experiments.ContinuationLifecycle.refusal_retry_accepted_after_cancellation' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.ContinuationLifecycle.refusal_retry_accepted_after_cancellation
/-- info: 'Minerva.Experiments.ContinuationLifecycle.refusal_retry_terminal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.ContinuationLifecycle.refusal_retry_terminal
/-- info: 'Minerva.Experiments.ContinuationLifecycle.unsolicited_cancellation_acknowledgement_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.ContinuationLifecycle.unsolicited_cancellation_acknowledgement_rejected
/-- info: 'Minerva.Experiments.ContinuationLifecycle.repeated_site_stale_occurrence' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.ContinuationLifecycle.repeated_site_stale_occurrence
/-- info: 'Minerva.Experiments.ContinuationLifecycle.same_issuer_replacement_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.ContinuationLifecycle.same_issuer_replacement_rejected
/-- info: 'Minerva.Experiments.ContinuationLifecycle.wrong_word_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.ContinuationLifecycle.wrong_word_rejected
/-- info: 'Minerva.Experiments.ContinuationLifecycle.stale_generation_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.ContinuationLifecycle.stale_generation_rejected
/-- info: 'Minerva.Experiments.ContinuationLifecycle.wrong_version_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.ContinuationLifecycle.wrong_version_rejected
/-- info: 'Minerva.Experiments.ContinuationLifecycle.missing_disposition_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.ContinuationLifecycle.missing_disposition_rejected
