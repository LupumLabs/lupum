import Minerva.Verification.DependentPayload.PublicWriterRepresentation
import Minerva.Transition.Matching

/-! Finite source rounds with a changing family of original returns. The public
selector reads only the accepted descriptor. Installation and retirement update
the retained family as data; local proofs derive its representation after each
actual generated operation. Historical removal records confer no authority. -/

namespace Minerva.Verification.DependentPayload.PublicWriterRounds

open Aeneas Aeneas.Std Result
open dependent_writer.public_writer
open _root_.public_controller (Control ReplyCode Boundary Request)
open MinervaOrder.Spine Minerva.Transition
open PublicWriterExecution PublicWriterStorage PublicWriterGrantedEntry
open PublicWriterRepresentation

/-- An accepted observation of the actual current generated snapshot. -/
def Observed (store : Store) (request : Request) (boundary : Boundary) : Prop :=
  ∃ view, snapshot store = ok view ∧
    _root_.public_controller.observe view request = ok (some boundary)

theorem Observed.before {store : Store} {request : Request} {boundary : Boundary}
    (observed : Observed store request boundary) :
    _root_.public_controller.before boundary = ok store.control := by
  obtain ⟨view, actual, accepted⟩ := observed
  obtain ⟨actualView, actualSnapshot, mode⟩ := snapshot_total store
  have same := Result.ok.inj (actual.symm.trans actualSnapshot)
  have faithful := (PublicController.observe_faithful accepted).1
  simpa only [same, mode] using faithful

theorem Observed.returning {store : Store} {boundary : Boundary}
    (observed : Observed store .Return boundary) :
    _root_.public_controller.choose boundary = ok (keepCode store.control) ∧
      _root_.public_controller.next_control boundary = ok (afterInstall store.control) := by
  obtain ⟨view, actual, accepted⟩ := observed
  obtain ⟨actualView, actualSnapshot, mode⟩ := snapshot_total store
  have same := Result.ok.inj (actual.symm.trans actualSnapshot)
  have currentMode : PublicController.mode view = store.control := by rw [same]; exact mode
  cases view <;> simp [_root_.public_controller.observe] at accepted
  all_goals subst boundary
  all_goals rw [← currentMode]; exact ⟨rfl, rfl⟩

theorem Observed.maintaining {store : Store} {boundary : Boundary}
    (observed : Observed store .Maintain boundary) :
    _root_.public_controller.choose boundary = ok .Tick ∧
      _root_.public_controller.next_control boundary = ok store.control := by
  have before := observed.before
  obtain ⟨view, _, accepted⟩ := observed
  have faithful := (PublicController.observe_faithful accepted).1
  have same := Result.ok.inj (faithful.symm.trans before)
  cases view <;> simp [_root_.public_controller.observe, PublicController.control_exact] at accepted
  all_goals subst boundary
  all_goals rw [← same]; exact ⟨rfl, rfl⟩

theorem Observed.retiring {store : Store} {boundary : Boundary} {selected : Bool}
    (observed : Observed store .RetireOldest boundary)
    (selectedOldest : oldest store.control = some selected) :
    _root_.public_controller.choose boundary = ok (dropCode selected) ∧
      _root_.public_controller.next_control boundary = ok (afterRetire store.control) := by
  obtain ⟨view, actual, accepted⟩ := observed
  obtain ⟨actualView, actualSnapshot, mode⟩ := snapshot_total store
  have same := Result.ok.inj (actual.symm.trans actualSnapshot)
  have currentMode : PublicController.mode view = store.control := by rw [same]; exact mode
  cases view <;> simp [_root_.public_controller.observe] at accepted
  all_goals subst boundary
  all_goals simp only [PublicController.mode] at currentMode
  all_goals rw [← currentMode] at selectedOldest ⊢
  all_goals cases selected <;> simp [oldest] at selectedOldest
  all_goals exact ⟨rfl, rfl⟩

theorem Observed.using_next {store : Store} {left right : Bool} {boundary : Boundary}
    (observed : Observed store (.Use left right) boundary) :
    _root_.public_controller.next_control boundary = ok store.control := by
  have faithful := observed.before
  obtain ⟨view, _, accepted⟩ := observed
  have request := (PublicController.observe_faithful accepted).2
  cases boundary <;> simp [_root_.public_controller.request] at request
  rename_i useView
  cases useView <;> exact faithful

theorem use_observed (store : Store) (query : Key) (boundary : Boundary)
    (observed : observe_use store query = ok (some boundary)) :
    Observed store (useRequest store query) boundary := by
  obtain ⟨view, actual, _⟩ := snapshot_total store
  exact ⟨view, actual, (observe_exact store query view actual).symm.trans observed⟩

/-- A record of an actual returned removal, with the exact original association.
It is proof bookkeeping, not an additional runtime owner or a grant. -/
structure Retirement where
  source : Store
  original : Original
  returned : Retired

def Retirement.Valid (record : Retirement) : Prop :=
  (retired record.source).removed = some record.returned ∧
    RemovedRep record.original record.returned ∧
    ∃ back, Store.retire_oldest record.source = ok (retired record.source, back)

structure World where
  store : Store
  originals : Originals
  history : List Retirement

def Valid (world : World) : Prop :=
  Rep world.originals (idle world.store) ∧ ∀ record ∈ world.history, record.Valid

def remember (world : World) (selected : Bool) : List Retirement :=
  match world.originals selected, (retired world.store).removed with
  | some original, some removed => ⟨world.store, original, removed⟩ :: world.history
  | _, _ => world.history

inductive Action where
  | install (original : Original)
  | maintain (first second : Bool)
  | retire
  | use (query : Key)

def Action.call : Action → Call
  | .install original => .install original.key.epoch original.returned.receipt.owner
  | .maintain first second => .maintain first second
  | .retire => .retire
  | .use query => .use query

/-- Actual source response code is recorded separately from the selector result. -/
structure Round where
  boundary : Boundary
  action : Action
  code : ReplyCode

inductive Step : World → Round → World → Prop
  | install (world : World) (original : Original) (boundary : Boundary)
      (room : Room world.store.control)
      (counter : world.store.next_occurrence = some original.key.occurrence)
      (cut : original.returned.returnedResidual = idle world.store)
      (observed : Observed world.store .Return boundary) :
      Step world ⟨boundary, .install original, keepCode world.store.control⟩
        ⟨(installed world.store original.key.epoch original.key.occurrence
          original.returned.receipt.owner).store,
          updateOriginals world.originals (nextSlot world.store.control) (some original), world.history⟩
  | maintain (world : World) (first second : Bool) (boundary : Boundary)
      (observed : Observed world.store .Maintain boundary) :
      Step world ⟨boundary, .maintain first second, .Tick⟩
        ⟨(maintained world.store first second).store, world.originals, world.history⟩
  | retire (world : World) (selected : Bool) (boundary : Boundary)
      (selectedOldest : oldest world.store.control = some selected)
      (observed : Observed world.store .RetireOldest boundary) :
      Step world ⟨boundary, .retire, dropCode selected⟩
        ⟨(retired world.store).store, updateOriginals world.originals selected none,
          remember world selected⟩
  | enter (world : World) (query : Key) (boundary : Boundary) (selected : Bool)
      (original : Original) (retained : world.originals selected = some original)
      (observed : observe_use world.store query = ok (some boundary))
      (chosen : _root_.public_controller.choose boundary = ok (enterCode selected)) :
      Step world ⟨boundary, .use query, enterCode selected⟩
        ⟨(successor original selected world.store).store, world.originals, world.history⟩
  | unavailable (world : World) (query : Key) (boundary : Boundary)
      (observed : observe_use world.store query = ok (some boundary))
      (chosen : _root_.public_controller.choose boundary = ok .Unavailable) :
      Step world ⟨boundary, .use query, .Unavailable⟩ world

def system : LTS World Round := ⟨Step⟩

/-- These functions inspect only the public descriptor. Totality is proved by
the generated controller, while the fallback keeps the definitions executable. -/
def selectedCode (boundary : Boundary) : ReplyCode :=
  match _root_.public_controller.choose boundary with
  | ok code => code
  | _ => .Unavailable

def selectedControl (boundary : Boundary) : Control :=
  match _root_.public_controller.next_control boundary with
  | ok control => control
  | _ => .Empty

def selector : Selector World Round Control ReplyCode Unit where
  reply _ _ _ round _ := ⟨[selectedCode round.boundary], selectedControl round.boundary, ()⟩

def abstract : LTS Control ReplyCode where
  step before code after := ∃ boundary,
    _root_.public_controller.before boundary = ok before ∧
    _root_.public_controller.choose boundary = ok code ∧
    _root_.public_controller.next_control boundary = ok after

def Related (world : World) (control : Control) (_memory : Unit) : Prop :=
  Valid world ∧ control = world.store.control

def observeRound (round : Round) : List ReplyCode := [round.code]

theorem selector_public (first last : World) (control : Control) (round : Round) :
    selector.reply first control () round last =
      ⟨[selectedCode round.boundary], selectedControl round.boundary, ()⟩ := rfl

theorem Step.preserved {first last : World} {round : Round}
    (legal : Step first round last) (valid : Valid first) : Valid last := by
  obtain ⟨represented, history⟩ := valid
  cases legal with
  | install original boundary room counter cut observed =>
      exact ⟨install_preserved represented original room counter, history⟩
  | maintain left right boundary observed =>
      exact ⟨maintain_preserved represented left right, history⟩
  | retire selected boundary selectedOldest observed =>
      obtain ⟨original, removed, retained, returned, associated, post⟩ :=
        retire_preserved represented selected selectedOldest
      refine ⟨post, ?_⟩
      simp only [remember, retained, returned]
      intro record member
      rcases List.mem_cons.mp member with same | old
      · subst record
        exact ⟨returned, associated, (retire_exact first.store).imp fun _ pair => pair.1⟩
      · exact history record old
  | enter query boundary selected original retained observed chosen =>
      exact ⟨represented.use_preserved selected original retained, history⟩
  | unavailable => exact ⟨represented, history⟩

/-- Every admitted recorded round is an equation of the actual source method.
No constructor contains an assumed completed outcome or successor Rep. -/
theorem Step.generated {first last : World} {round : Round}
    (legal : Step first round last) (valid : Valid first) :
    CallStep (idle first.store) round.action.call (idle last.store) := by
  have represented := valid.1
  cases legal with
  | install original boundary room counter cut observed =>
      obtain ⟨back, source, _, _⟩ := install_source represented original room counter
      exact ⟨rfl, rfl, _, back, source, rfl⟩
  | maintain left right boundary observed =>
      obtain ⟨back, source, _⟩ := maintain_exact first.store left right
      exact ⟨rfl, rfl, _, back, source, rfl⟩
  | retire selected boundary selectedOldest observed =>
      obtain ⟨back, source, _⟩ := retire_exact first.store
      exact ⟨rfl, rfl, _, back, source, rfl⟩
  | enter query boundary selected original retained observed chosen =>
      obtain ⟨actual, actualAt, _, ready⟩ := represented.selected_original query boundary selected observed chosen
      have same : original = actual := Option.some.inj (retained.symm.trans actualAt)
      subst actual
      obtain ⟨back, source, _, _⟩ := entry_public_call original selected first.store
        query boundary ready observed chosen
      exact ⟨rfl, rfl, _, back, source, rfl, rfl⟩
  | unavailable query boundary observed chosen =>
      obtain ⟨back, source, _⟩ := use_query_unavailable first.store query boundary observed chosen
      exact ⟨rfl, rfl, _, back, source, rfl, rfl⟩

theorem retired_control (store : Store) (selected : Bool) (removed : Retired)
    (selectedOldest : oldest store.control = some selected)
    (returned : (retired store).removed = some removed) :
    (retired store).store.control = afterRetire store.control := by
  simp only [retired, selectedOldest] at returned ⊢
  cases actual : removal (getCell store selected) <;> simp_all

/-- The independently recorded actual reply agrees with the public chooser,
and completed source bookkeeping agrees with its public control transition. -/
theorem Step.public {first last : World} {round : Round}
    (legal : Step first round last) (valid : Valid first) :
    _root_.public_controller.before round.boundary = ok first.store.control ∧
      _root_.public_controller.choose round.boundary = ok round.code ∧
      _root_.public_controller.next_control round.boundary = ok last.store.control := by
  cases legal with
  | install original boundary room counter cut observed =>
      exact ⟨observed.before, observed.returning.1, observed.returning.2⟩
  | maintain left right boundary observed =>
      exact ⟨observed.before, observed.maintaining.1, observed.maintaining.2⟩
  | retire selected boundary selectedOldest observed =>
      obtain ⟨original, removed, _, returned, _, _⟩ := retire_preserved valid.1 selected selectedOldest
      exact ⟨observed.before, (observed.retiring selectedOldest).1,
        (observed.retiring selectedOldest).2.trans
          (congrArg (ok (α := Control)) (retired_control first.store selected removed selectedOldest returned)).symm⟩
  | enter query boundary selected original retained observed chosen =>
      have accepted := use_observed first.store query boundary observed
      refine ⟨accepted.before, chosen, ?_⟩
      simpa only [successor, idle,
        (completed_frame first.store selected (enterCode selected)
          (originalGrant original selected)).2.2.1] using accepted.using_next
  | unavailable query boundary observed chosen =>
      have accepted := use_observed first.store query boundary observed
      exact ⟨accepted.before, chosen, accepted.using_next⟩

theorem correct : selector.Correct system abstract Related observeRound (fun code => [code]) := by
  constructor
  intro first last control memory related round legal
  obtain ⟨valid, controlEq⟩ := related
  have publicFacts := legal.public valid
  have post := legal.preserved valid
  cases memory
  change abstract.Path [selectedCode round.boundary] control (selectedControl round.boundary) ∧
    Related last (selectedControl round.boundary) () ∧
    [round.code] = [selectedCode round.boundary].flatMap (fun code => [code])
  simp only [selectedCode, publicFacts.2.1, selectedControl, publicFacts.2.2]
  refine ⟨.cons ?_ (.nil _), ⟨post, rfl⟩, rfl⟩
  exact ⟨round.boundary, controlEq ▸ publicFacts.1, publicFacts.2.1, publicFacts.2.2⟩

/-- One existing selector fold covers every admitted finite changing-family run. -/
theorem run {first last : World} (execution : Execution system first last) (initial : Valid first) :
    let reply := selector.run execution first.store.control ()
    abstract.Path reply.word first.store.control reply.state ∧
      Valid last ∧ reply.state = last.store.control ∧
      execution.word.flatMap observeRound = reply.word.flatMap (fun code => [code]) := by
  obtain ⟨path, ⟨valid, control⟩, observed⟩ := correct.run execution ⟨initial, rfl⟩
  exact ⟨path, valid, control, observed⟩

/-- Project the same recorded trajectory to actual generated-call equations.
This uses the existing Execution carrier and preserves every source call label. -/
def sourceExecution {first last : World} (execution : Execution system first last)
    (initial : Valid first) : Execution environment (idle first.store) (idle last.store) :=
  match execution with
  | .nil _ => .nil _
  | .cons round legal rest => .cons round.action.call (legal.generated initial)
      (sourceExecution rest (legal.preserved initial))

theorem sourceExecution_word {first last : World} (execution : Execution system first last)
    (initial : Valid first) :
    (sourceExecution execution initial).word = execution.word.map (fun round => round.action.call) := by
  induction execution with
  | nil => rfl
  | cons round legal rest ih => exact congrArg (round.action.call :: ·) (ih (legal.preserved initial))

theorem word_prefix {first middle last : World}
    (earlier : Execution system first middle) (suffix : Execution system middle last) :
    ∃ tail, (selector.run (earlier.append suffix) first.store.control ()).word =
      (selector.run earlier first.store.control ()).word ++ tail :=
  selector.word_prefix earlier suffix first.store.control ()

theorem observe_return (store : Store) (room : Room store.control) :
    ∃ boundary, Observed store .Return boundary := by
  obtain ⟨view, snapshotEq, mode⟩ := snapshot_total store
  have domain : PublicController.EnvironmentalDomain view .Return := by
    change (PublicController.fifo (PublicController.mode view)).length < 2
    rw [mode]
    cases control : store.control <;> simp_all [Room, PublicController.fifo]
  obtain ⟨boundary, observed⟩ := (PublicController.observe_some_iff view .Return).mpr domain
  exact ⟨boundary, view, snapshotEq, observed⟩

theorem observe_maintain (store : Store) :
    ∃ boundary, Observed store .Maintain boundary := by
  obtain ⟨view, snapshotEq, _⟩ := snapshot_total store
  obtain ⟨boundary, observed⟩ :=
    (PublicController.observe_some_iff view .Maintain).mpr trivial
  exact ⟨boundary, view, snapshotEq, observed⟩

theorem observe_retire (store : Store) (selected : Bool)
    (nonempty : oldest store.control = some selected) :
    ∃ boundary, Observed store .RetireOldest boundary := by
  obtain ⟨view, snapshotEq, mode⟩ := snapshot_total store
  have domain : PublicController.EnvironmentalDomain view .RetireOldest := by
    change PublicController.fifo (PublicController.mode view) ≠ []
    rw [mode]
    cases control : store.control <;> simp_all [oldest, PublicController.fifo]
  obtain ⟨boundary, observed⟩ := (PublicController.observe_some_iff view .RetireOldest).mpr domain
  exact ⟨boundary, view, snapshotEq, observed⟩

/-- Preparation, including the finite issuer, precedes an admitted Return.
The supplied actual receipt is never rebuilt from a key or packet value. -/
theorem install_covered (world : World) (original : Original)
    (room : Room world.store.control)
    (counter : world.store.next_occurrence = some original.key.occurrence)
    (cut : original.returned.returnedResidual = idle world.store) :
    ∃ round last, round.action = .install original ∧ Step world round last := by
  obtain ⟨boundary, observed⟩ := observe_return world.store room
  exact ⟨_, _, rfl, .install world original boundary room counter cut observed⟩

theorem maintain_covered (world : World) (first second : Bool) :
    ∃ round last, round.action = .maintain first second ∧ Step world round last := by
  obtain ⟨boundary, observed⟩ := observe_maintain world.store
  exact ⟨_, _, rfl, .maintain world first second boundary observed⟩

theorem retire_covered (world : World) (selected : Bool)
    (nonempty : oldest world.store.control = some selected) :
    ∃ round last, round.action = .retire ∧ Step world round last := by
  obtain ⟨boundary, observed⟩ := observe_retire world.store selected nonempty
  exact ⟨_, _, rfl, .retire world selected boundary nonempty observed⟩

theorem use_codes (store : Store) (query : Key) (boundary : Boundary) (code : ReplyCode)
    (observed : observe_use store query = ok (some boundary))
    (chosen : _root_.public_controller.choose boundary = ok code) :
    code = .Enter0 ∨ code = .Enter1 ∨ code = .Unavailable := by
  obtain ⟨view, snapshotEq, _⟩ := snapshot_total store
  have accepted := (observe_exact store query view snapshotEq).symm.trans observed
  have domain := (PublicController.choose_exact accepted code).mp chosen
  cases code <;> simp_all [PublicController.CodeDomain, useRequest]

/-- Every represented current query is covered. Missing, spent and revoked
queries reach Unavailable; an Enter derives its exact current original owner. -/
theorem use_covered (world : World) (valid : Valid world) (query : Key) :
    ∃ round last, round.action = .use query ∧ Step world round last := by
  obtain ⟨boundary, observed⟩ := valid.1.observe_accepted query
  obtain ⟨code, chosen⟩ := PublicController.choose_total boundary
  rcases use_codes world.store query boundary code observed chosen with first | second | unavailable
  · subst code
    obtain ⟨original, retained, _, _⟩ := valid.1.selected_original query boundary false observed chosen
    exact ⟨_, _, rfl, .enter world query boundary false original retained observed chosen⟩
  · subst code
    obtain ⟨original, retained, _, _⟩ := valid.1.selected_original query boundary true observed chosen
    exact ⟨_, _, rfl, .enter world query boundary true original retained observed chosen⟩
  · subst code
    exact ⟨_, _, rfl, .unavailable world query boundary observed chosen⟩

theorem install_producer_source {world : World} (valid : Valid world) (original : Original)
    (room : Room world.store.control)
    (counter : world.store.next_occurrence = some original.key.occurrence) :
    ∃ back, produce_install world.store original.key.epoch original.input original.capacity
        original.index original.remaining original.before =
      ok (.Installed (installed world.store original.key.epoch original.key.occurrence
        original.returned.receipt.owner), back, original.returned.receipt.after) ∧
      back (.Installed (installed world.store original.key.epoch original.key.occurrence
        original.returned.receipt.owner)) =
        (world.store, original.returned.receipt.back (.Ok original.returned.receipt.owner)) :=
  produce_installed world.store original.key.epoch original.key.occurrence original.input
    original.capacity original.index original.remaining original.returned.receipt.after original.before
    original.returned.receipt.owner original.returned.receipt.back room counter
    (free_slot valid.1 room).2 original.actual_return

/-- At any reached Enter cut, actual public selection constructs the strong
entry for the retained original; the complete generated source suffix is kept.
The source-prefix restoration theorem is separate from this finite fold. -/
theorem entry_after_rounds {first last : World} (execution : Execution system first last)
    (initial : Valid first) (original : Original) (selected : Bool)
    (cut : original.returned.returnedResidual = idle first.store)
    (retained : last.originals selected = some original) (query : Key) (boundary : Boundary)
    (observed : observe_use last.store query = ok (some boundary))
    (chosen : _root_.public_controller.choose boundary = ok (enterCode selected)) :
    ∃ current : getCell last.store selected = .Ready original.key (.Active original.key.epoch)
        (some (eventFor original.key)) original.returned.receipt.owner,
      let certified := entry original selected last.store current
      ∃ _suffix : Execution environment original.returned.returnedResidual certified.pre,
        policy.acquire certified.pre certified.acquisition ∧
        policy.consume certified.acquisition.held certified.acquisition.grant certified.result ∧
        certified.result.restoration.grant = originalGrant original selected ∧
        policy.recorded certified.result.restoration ∧
        ∃ back, Store.use_query last.store query =
          ok (completed last.store selected (enterCode selected) (originalGrant original selected), back) ∧
          back (completed last.store selected (enterCode selected) (originalGrant original selected)) =
            restoredStore last.store selected original.key original.returned.receipt.owner := by
  have valid := (run execution initial).2.1
  obtain ⟨actual, actualAt, _, current⟩ := valid.1.selected_original query boundary selected observed chosen
  have same : original = actual := Option.some.inj (retained.symm.trans actualAt)
  subst actual
  refine ⟨current, ?_⟩
  let certified := entry original selected last.store current
  have suffix : Execution environment original.returned.returnedResidual certified.pre := by
    change Execution environment original.returned.returnedResidual (idle last.store)
    rw [cut]
    exact sourceExecution execution initial
  obtain ⟨back, called, _, restored⟩ := entry_public_call original selected last.store
    query boundary current observed chosen
  exact ⟨suffix, certified.current_acquisition, certified.same_grant.1,
    certified.completed.sameGrant, certified.recorded, back, called, restored⟩

/-- Issuance evidence survives retirement as well as live-family updates. -/
theorem Step.issued {first last : World} {round : Round}
    (legal : Step first round last) (key : Key)
    (prior : IssuedBefore key first.store.next_occurrence) :
    IssuedBefore key last.store.next_occurrence := by
  cases legal with
  | install original boundary room counter cut observed =>
      apply previously_issued_after key original.key.occurrence
      simpa only [counter] using prior
  | maintain => exact prior
  | retire selected boundary selectedOldest observed =>
      change IssuedBefore key (retired first.store).store.next_occurrence
      rw [retired_issuer]
      exact prior
  | enter query boundary selected original retained observed chosen =>
      simpa only [successor, idle,
        (completed_frame first.store selected (enterCode selected)
          (originalGrant original selected)).2.2.2.1] using prior
  | unavailable => exact prior

theorem issued_through_rounds {first last : World} (execution : Execution system first last)
    (key : Key) (prior : IssuedBefore key first.store.next_occurrence) :
    IssuedBefore key last.store.next_occurrence := by
  induction execution with
  | nil => exact prior
  | cons round legal rest ih => exact ih (legal.issued key prior)

/-- An original's old key cannot be reissued later in this source lineage,
including after its live-family association has been removed by retirement. -/
theorem old_key_not_reissued {first last : World} (execution : Execution system first last)
    (initial : Valid first) (selected : Bool) (original : Original)
    (retained : first.originals selected = some original) (fresh epoch : U32)
    (next : last.store.next_occurrence = some fresh) : original.key ≠ ⟨fresh, epoch⟩ := by
  apply issued_key_ne original.key fresh epoch
  have prior := issued_through_rounds execution original.key (initial.1.issued selected original retained)
  simpa only [next] using prior

end Minerva.Verification.DependentPayload.PublicWriterRounds

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.Observed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.Observed

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.Observed.before' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.Observed.before

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.Observed.returning' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.Observed.returning

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.Observed.maintaining' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.Observed.maintaining

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.Observed.retiring' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.Observed.retiring

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.Observed.using_next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.Observed.using_next

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.use_observed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.use_observed

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.Retirement.Valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.Retirement.Valid

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.Valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.Valid

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.remember' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.remember

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.Action.call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.Action.call

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.system' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.system

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.selectedCode' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.selectedCode

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.selectedControl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.selectedControl

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.selector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.selector

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.abstract' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.abstract

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.Related' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.Related

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.observeRound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.observeRound

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.selector_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.selector_public

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.Step.preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.Step.preserved

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.Step.generated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.Step.generated

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.retired_control' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.retired_control

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.Step.public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.Step.public

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.correct

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.run

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.sourceExecution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.sourceExecution

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.sourceExecution_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.sourceExecution_word

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.word_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.word_prefix

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.observe_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.observe_return

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.observe_maintain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.observe_maintain

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.observe_retire' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.observe_retire

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.install_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.install_covered

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.maintain_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.maintain_covered

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.retire_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.retire_covered

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.use_codes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.use_codes

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.use_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.use_covered

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.install_producer_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.install_producer_source

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.entry_after_rounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.entry_after_rounds

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.Step.issued' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.Step.issued

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.issued_through_rounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.issued_through_rounds

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRounds.old_key_not_reissued' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRounds.old_key_not_reissued
