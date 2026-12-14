import Minerva.Process.Scoped.Handoff
import Minerva.Process.Scoped.Zipper

/-! A closed name-sensitive handoff retains the returned name after acknowledgement. -/

namespace Minerva.Process.Scoped.AcknowledgedHandoff

open MinervaOrder.Spine

inductive Stage
  | offered | received | worked | acknowledged
  deriving DecidableEq

private def retained : Process 3 := .output ⟨2⟩ 0 0 .zero
private def awaiting : Process 2 := .input ⟨1⟩ 0 retained
private def acknowledging : Process 2 := .output ⟨1⟩ 0 0 .zero
private def working : Process 2 := .silent ⟨0⟩ acknowledging

def source (names : Handoff.Names) : Source where
  process := .restrict names.channel
    (.parallel (.restrict names.owner (.output ⟨0⟩ 1 0 awaiting))
      (.input ⟨0⟩ 0 working))
  prefixes_unique := by simp [Process.prefixes, awaiting, retained, working, acknowledging]
  origins_unique := by simp [Process.origins, awaiting, retained, working, acknowledging, names.separate]

private def listener (names : Handoff.Names) : Environment 1 :=
  Environment.extend Fin.elim0 names.channel

private def holder (names : Handoff.Names) : Environment 2 :=
  (listener names).extend names.owner

/-- The receiver's actual input-bound name remains available through hidden work. -/
def receivedCut (names : Handoff.Names) (payload : Origin)
    (allocated : Multiset Origin := {names.channel, names.owner}) : Zipper.Cut :=
  ⟨{.input ⟨1⟩ 0 retained (holder names)},
    {.silent ⟨0⟩ acknowledging ((listener names).extend payload)}, allocated⟩

/-- Both acknowledgement coordinates use the received name, not the captured expected owner. -/
def workedCut (names : Handoff.Names) (payload : Origin)
    (allocated : Multiset Origin := {names.channel, names.owner}) : Zipper.Cut :=
  ⟨{.input ⟨1⟩ 0 retained (holder names)},
    {.output ⟨1⟩ 0 0 .zero ((listener names).extend payload)}, allocated⟩

def cut (names : Handoff.Names) : Stage → Zipper.Cut
  | .offered =>
    ⟨{.output ⟨0⟩ 1 0 awaiting (holder names)},
      {.input ⟨0⟩ 0 working (listener names)}, {names.channel, names.owner}⟩
  | .received => receivedCut names names.owner
  | .worked => workedCut names names.owner
  | .acknowledged =>
    ⟨{.output ⟨2⟩ 0 0 .zero ((holder names).extend names.owner)}, 0,
      {names.channel, names.owner}⟩

def sendEvent (names : Handoff.Names) : Zipper.Event :=
  .send ⟨0⟩ ⟨0⟩ names.channel names.owner

def workEvent : Zipper.Event := .peer (.silent ⟨0⟩)

def ackEvent (names : Handoff.Names) : Zipper.Event :=
  .receive ⟨1⟩ ⟨1⟩ names.owner names.owner

inductive Advance (names : Handoff.Names) : Stage → Zipper.Event → Stage → Prop
  | send : Advance names .offered (sendEvent names) .received
  | work : Advance names .received workEvent .worked
  | ack : Advance names .worked (ackEvent names) .acknowledged

def system (names : Handoff.Names) : LTS Stage Zipper.Event := ⟨Advance names⟩

theorem initial_erase (names : Handoff.Names) :
    (cut names .offered).erase = (source names).initial := by
  simp [cut, source, Source.initial, expose, State.pending, State.merge, Zipper.Cut.erase,
    holder, listener, awaiting, working, Multiset.singleton_add]

private theorem output_terminal {n : Nat} (id : OutputId) (subject payload : Fin n)
    (body : Process n) (env : Environment n) (allocated : Multiset Origin) :
    Scoped.system.Terminal ⟨{.output id subject payload body env}, allocated⟩ := by
  rw [State.terminal_iff]
  simp [State.enabled, State.offers, Closure.offer, Offer.isSilent, Offer.matches]

private theorem input_terminal {n : Nat} (id : InputId) (subject : Fin n)
    (body : Process (n + 1)) (env : Environment n) (allocated : Multiset Origin) :
    Scoped.system.Terminal ⟨{.input id subject body env}, allocated⟩ := by
  rw [State.terminal_iff]
  simp [State.enabled, State.offers, Closure.offer, Offer.isSilent, Offer.matches]

private theorem single_silent_iff {n : Nat} (id : SilentId) (body : Process n)
    (env : Environment n) (allocated : Multiset Origin) (action : Action) (next : State) :
    Scoped.Step ⟨{.silent id body env}, allocated⟩ action next ↔
      action = .silent id ∧
        next = ⟨(expose body env).active, (expose body env).allocated + allocated⟩ := by
  constructor
  · intro step
    generalize equation : (⟨{.silent id body env}, allocated⟩ : State) = before at step
    cases step with
    | silent other continuation environment frame =>
      have member : Closure.silent other continuation environment ∈
          ({.silent id body env} : Multiset Closure) := by
        have active := congrArg State.active equation
        dsimp only at active
        rw [active]
        simp [State.pending, State.merge]
      simp only [Multiset.mem_singleton] at member
      cases member
      have empty : frame = ⟨0, allocated⟩ := by
        cases frame
        simp_all [State.pending, State.merge]
      exact ⟨rfl, by rw [empty]; simp [State.merge]⟩
    | communicate output input subject payload receiver left right sender recipient frame matching =>
      have member : Closure.output output subject payload left sender ∈
          ({.silent id body env} : Multiset Closure) := by
        have active := congrArg State.active equation
        dsimp only at active
        rw [active]
        simp [State.pending, State.merge]
      simp at member
  · rintro ⟨rfl, rfl⟩
    simpa [State.pending, State.merge] using Scoped.Step.silent id body env ⟨0, allocated⟩

private theorem send_iff {n m : Nat} (output : OutputId) (input : InputId)
    (subject payload : Fin n) (receiver : Fin m) (left : Process n) (right : Process (m + 1))
    (sender : Environment n) (recipient : Environment m) (allocated : Multiset Origin)
    (event : Zipper.Event) (next : Zipper.Cut) :
    Zipper.Step ⟨{.output output subject payload left sender},
        {.input input receiver right recipient}, allocated⟩ event next ↔
      sender subject = recipient receiver ∧
      event = .send output input (sender subject) (sender payload) ∧
      next = ⟨(expose left sender).active,
        (expose right (recipient.extend (sender payload))).active,
        (expose left sender).allocated +
          (expose right (recipient.extend (sender payload))).allocated + allocated⟩ := by
  constructor
  · intro step
    generalize equation : (⟨{.output output subject payload left sender},
      {.input input receiver right recipient}, allocated⟩ : Zipper.Cut) = before at step
    cases step with
    | component localStep =>
      rw [← equation] at localStep
      exact False.elim (output_terminal output subject payload left sender allocated _ _ localStep)
    | peer localStep =>
      rw [← equation] at localStep
      exact False.elim (input_terminal input receiver right recipient allocated _ _ localStep)
    | send out inp subj value recv l r send receive component peer history matching =>
      have componentEq := congrArg Zipper.Cut.component equation
      have peerEq := congrArg Zipper.Cut.peer equation
      dsimp only at componentEq peerEq
      have outMember : Closure.output out subj value l send ∈
          ({.output output subject payload left sender} : Multiset Closure) := by
        rw [componentEq]; simp
      have inMember : Closure.input inp recv r receive ∈
          ({.input input receiver right recipient} : Multiset Closure) := by
        rw [peerEq]; simp
      simp only [Multiset.mem_singleton] at outMember inMember
      cases outMember
      cases inMember
      have componentEmpty : component = 0 := by
        simpa only [← Multiset.cons_zero, Multiset.cons_inj_right] using componentEq.symm
      have peerEmpty : peer = 0 := by
        simpa only [← Multiset.cons_zero, Multiset.cons_inj_right] using peerEq.symm
      have historyEq := congrArg Zipper.Cut.allocated equation
      cases componentEmpty
      cases peerEmpty
      cases historyEq
      exact ⟨matching, rfl, by simp⟩
    | receive out inp subj value recv l r send receive component peer history matching =>
      have member : Closure.input inp recv r receive ∈
          ({.output output subject payload left sender} : Multiset Closure) := by
        have componentEq := congrArg Zipper.Cut.component equation
        dsimp only at componentEq
        rw [componentEq]; simp
      simp at member
  · rintro ⟨matching, rfl, rfl⟩
    simpa using Zipper.Step.send output input subject payload receiver left right sender recipient
      0 0 allocated matching

private theorem receive_iff {n m : Nat} (output : OutputId) (input : InputId)
    (subject payload : Fin n) (receiver : Fin m) (left : Process n) (right : Process (m + 1))
    (sender : Environment n) (recipient : Environment m) (allocated : Multiset Origin)
    (event : Zipper.Event) (next : Zipper.Cut) :
    Zipper.Step ⟨{.input input receiver right recipient},
        {.output output subject payload left sender}, allocated⟩ event next ↔
      sender subject = recipient receiver ∧
      event = .receive output input (sender subject) (sender payload) ∧
      next = ⟨(expose right (recipient.extend (sender payload))).active,
        (expose left sender).active,
        (expose left sender).allocated +
          (expose right (recipient.extend (sender payload))).allocated + allocated⟩ := by
  constructor
  · intro step
    generalize equation : (⟨{.input input receiver right recipient},
      {.output output subject payload left sender}, allocated⟩ : Zipper.Cut) = before at step
    cases step with
    | component localStep =>
      rw [← equation] at localStep
      exact False.elim (input_terminal input receiver right recipient allocated _ _ localStep)
    | peer localStep =>
      rw [← equation] at localStep
      exact False.elim (output_terminal output subject payload left sender allocated _ _ localStep)
    | send out inp subj value recv l r send receive component peer history matching =>
      have member : Closure.output out subj value l send ∈
          ({.input input receiver right recipient} : Multiset Closure) := by
        have componentEq := congrArg Zipper.Cut.component equation
        dsimp only at componentEq
        rw [componentEq]; simp
      simp at member
    | receive out inp subj value recv l r send receive component peer history matching =>
      have componentEq := congrArg Zipper.Cut.component equation
      have peerEq := congrArg Zipper.Cut.peer equation
      dsimp only at componentEq peerEq
      have outMember : Closure.output out subj value l send ∈
          ({.output output subject payload left sender} : Multiset Closure) := by
        rw [peerEq]; simp
      have inMember : Closure.input inp recv r receive ∈
          ({.input input receiver right recipient} : Multiset Closure) := by
        rw [componentEq]; simp
      simp only [Multiset.mem_singleton] at outMember inMember
      cases outMember
      cases inMember
      have componentEmpty : component = 0 := by
        simpa only [← Multiset.cons_zero, Multiset.cons_inj_right] using componentEq.symm
      have peerEmpty : peer = 0 := by
        simpa only [← Multiset.cons_zero, Multiset.cons_inj_right] using peerEq.symm
      have historyEq := congrArg Zipper.Cut.allocated equation
      cases componentEmpty
      cases peerEmpty
      cases historyEq
      exact ⟨matching, rfl, by simp⟩
  · rintro ⟨matching, rfl, rfl⟩
    simpa using Zipper.Step.receive output input subject payload receiver left right sender recipient
      0 0 allocated matching

private theorem peer_work_iff {n m : Nat} (input : InputId) (subject : Fin n)
    (waiting : Process (n + 1)) (recipient : Environment n)
    (silent : SilentId) (body : Process m) (worker : Environment m)
    (allocated : Multiset Origin) (event : Zipper.Event) (next : Zipper.Cut) :
    Zipper.Step ⟨{.input input subject waiting recipient},
        {.silent silent body worker}, allocated⟩ event next ↔
      event = .peer (.silent silent) ∧
        next = ⟨{.input input subject waiting recipient}, (expose body worker).active,
          (expose body worker).allocated + allocated⟩ := by
  constructor
  · intro step
    generalize equation : (⟨{.input input subject waiting recipient},
      {.silent silent body worker}, allocated⟩ : Zipper.Cut) = before at step
    cases step with
    | component localStep =>
      rw [← equation] at localStep
      exact False.elim (input_terminal input subject waiting recipient allocated _ _ localStep)
    | peer localStep =>
      rw [← equation] at localStep
      rcases (single_silent_iff silent body worker allocated _ _).mp localStep with ⟨rfl, rfl⟩
      exact ⟨rfl, by rw [← equation]⟩
    | send out inp subj value recv l r send receive component peer history matching =>
      have member : Closure.output out subj value l send ∈
          ({.input input subject waiting recipient} : Multiset Closure) := by
        have componentEq := congrArg Zipper.Cut.component equation
        dsimp only at componentEq
        rw [componentEq]; simp
      simp at member
    | receive out inp subj value recv l r send receive component peer history matching =>
      have member : Closure.output out subj value l send ∈
          ({.silent silent body worker} : Multiset Closure) := by
        have peerEq := congrArg Zipper.Cut.peer equation
        dsimp only at peerEq
        rw [peerEq]; simp
      simp at member
  · rintro ⟨rfl, rfl⟩
    exact Zipper.Step.peer
      (before := ⟨{.input input subject waiting recipient}, {.silent silent body worker}, allocated⟩)
      ((single_silent_iff silent body worker allocated _ _).mpr ⟨rfl, rfl⟩)

theorem offered_step_iff (names : Handoff.Names) (event : Zipper.Event) (next : Zipper.Cut) :
    Zipper.Step (cut names .offered) event next ↔
      event = sendEvent names ∧ next = cut names .received := by
  have exactStep := send_iff ⟨0⟩ ⟨0⟩ (1 : Fin 2) 0 (0 : Fin 1) awaiting working
    (holder names) (listener names) {names.channel, names.owner} event next
  change Zipper.Step (cut names .offered) event next ↔
    names.channel = names.channel ∧ event = sendEvent names ∧ next = cut names .received at exactStep
  simpa using exactStep

theorem received_step_iff (names : Handoff.Names) (event : Zipper.Event) (next : Zipper.Cut) :
    Zipper.Step (cut names .received) event next ↔
      event = workEvent ∧ next = cut names .worked := by
  simpa [cut, receivedCut, workedCut, acknowledging, workEvent, holder, expose, State.pending] using
    peer_work_iff ⟨1⟩ (0 : Fin 2) retained (holder names) ⟨0⟩ acknowledging
      (holder names) {names.channel, names.owner} event next

theorem worked_step_iff (names : Handoff.Names) (event : Zipper.Event) (next : Zipper.Cut) :
    Zipper.Step (cut names .worked) event next ↔
      event = ackEvent names ∧ next = cut names .acknowledged := by
  simpa [cut, workedCut, retained, ackEvent, holder, listener, Environment.extend,
    expose, State.pending] using
    receive_iff ⟨1⟩ ⟨1⟩ (0 : Fin 2) 0 (0 : Fin 2) .zero retained
      (holder names) (holder names) {names.channel, names.owner} event next

/-- Foreign names may be allocated and known; raw acknowledgement still compares the subjects. -/
theorem wrong_ack_terminal (names : Handoff.Names) (payload : Origin)
    (allocated : Multiset Origin) (wrong : payload ≠ names.owner) :
    Zipper.system.Terminal (workedCut names payload allocated) := by
  rw [Zipper.terminal_iff, State.terminal_iff]
  simp [workedCut, Zipper.Cut.erase, State.enabled, State.offers, Closure.offer,
    Offer.isSilent, Offer.matches, holder, listener, Environment.extend, wrong]

theorem wrong_ack_blocked (names : Handoff.Names) (payload : Origin)
    (allocated : Multiset Origin) (wrong : payload ≠ names.owner) :
    (workedCut names payload allocated).erase.readiness = .blocked := by
  apply (State.readiness_blocked _).mpr
  exact ⟨by simp [workedCut, Zipper.Cut.erase],
    (Zipper.terminal_iff _).mp (wrong_ack_terminal names payload allocated wrong)⟩

theorem received_worked_known (names : Handoff.Names) (payload : Origin)
    (allocated : Multiset Origin) (channelKnown : names.channel ∈ allocated)
    (ownerKnown : names.owner ∈ allocated) (payloadKnown : payload ∈ allocated) :
    (receivedCut names payload allocated).erase.Known ∧
      (workedCut names payload allocated).erase.Known := by
  have emptyKnown : Environment.Known (Fin.elim0 : Environment 0) allocated := fun i => Fin.elim0 i
  have channelEnv := Environment.extend_known emptyKnown channelKnown
  have ownerEnv := Environment.extend_known channelEnv ownerKnown
  have payloadEnv := Environment.extend_known channelEnv payloadKnown
  constructor <;> simpa [State.Known, Zipper.Cut.erase, receivedCut, workedCut, Closure.Known,
    holder, listener] using And.intro ownerEnv payloadEnv

theorem allocation_history (names : Handoff.Names) (stage : Stage) :
    (cut names stage).allocated = {names.channel, names.owner} := by
  cases stage <;> rfl

theorem enabled_iff (names : Handoff.Names) (stage : Stage) :
    (cut names stage).erase.enabled = true ↔ stage ≠ .acknowledged := by
  cases stage with
  | offered =>
    have enabled := (State.enabled_iff _).mpr
      ⟨_, _, ((offered_step_iff names _ _).mpr ⟨rfl, rfl⟩).erase⟩
    simp [enabled]
  | received =>
    have enabled := (State.enabled_iff _).mpr
      ⟨_, _, ((received_step_iff names _ _).mpr ⟨rfl, rfl⟩).erase⟩
    simp [enabled]
  | worked =>
    have enabled := (State.enabled_iff _).mpr
      ⟨_, _, ((worked_step_iff names _ _).mpr ⟨rfl, rfl⟩).erase⟩
    simp [enabled]
  | acknowledged =>
    simp [cut, Zipper.Cut.erase, State.enabled, State.offers, Closure.offer,
      Offer.isSilent, Offer.matches]

theorem terminal_iff (names : Handoff.Names) (stage : Stage) :
    Zipper.system.Terminal (cut names stage) ↔ stage = .acknowledged := by
  rw [Zipper.terminal_iff, State.terminal_iff, ← Bool.not_eq_true, enabled_iff]
  simp

theorem acknowledged_blocked (names : Handoff.Names) :
    (cut names .acknowledged).erase.readiness = .blocked := by
  apply (State.readiness_blocked _).mpr
  exact ⟨by simp [cut, Zipper.Cut.erase],
    (Zipper.terminal_iff _).mp ((terminal_iff names .acknowledged).mpr rfl)⟩

theorem acknowledged_not_finished (names : Handoff.Names) :
    (cut names .acknowledged).erase.readiness ≠ .finished := by
  rw [acknowledged_blocked]
  decide

theorem step_iff (names : Handoff.Names) (stage : Stage) (event : Zipper.Event) (next : Zipper.Cut) :
    Zipper.Step (cut names stage) event next ↔
      ∃ after, Advance names stage event after ∧ next = cut names after := by
  cases stage with
  | offered =>
    rw [offered_step_iff]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨_, .send, rfl⟩
    · rintro ⟨after, advance, rfl⟩; cases advance; exact ⟨rfl, rfl⟩
  | received =>
    rw [received_step_iff]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨_, .work, rfl⟩
    · rintro ⟨after, advance, rfl⟩; cases advance; exact ⟨rfl, rfl⟩
  | worked =>
    rw [worked_step_iff]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨_, .ack, rfl⟩
    · rintro ⟨after, advance, rfl⟩; cases advance; exact ⟨rfl, rfl⟩
  | acknowledged =>
    constructor
    · intro step
      exact False.elim (((terminal_iff names .acknowledged).mpr rfl) event next step)
    · rintro ⟨after, advance, _⟩; cases advance

/-- Neither singleton side can reduce before the actual cross communication. -/
theorem offered_local_terminal (names : Handoff.Names) :
    Scoped.system.Terminal ⟨(cut names .offered).component, (cut names .offered).allocated⟩ ∧
      Scoped.system.Terminal ⟨(cut names .offered).peer, (cut names .offered).allocated⟩ :=
  ⟨output_terminal ⟨0⟩ 1 0 awaiting (holder names) {names.channel, names.owner},
    input_terminal ⟨0⟩ 0 working (listener names) {names.channel, names.owner}⟩

private theorem path_lift (names : Handoff.Names) {stage : Stage}
    {events : List Zipper.Event} {next : Zipper.Cut}
    (path : Zipper.system.Path events (cut names stage) next) :
    ∃ after, (system names).Path events stage after ∧ next = cut names after := by
  generalize equation : cut names stage = before at path
  induction path generalizing stage with
  | nil => exact ⟨stage, .nil _, equation.symm⟩
  | cons first tail ih =>
    rw [← equation] at first
    obtain ⟨middle, advance, represented⟩ := (step_iff names _ _ _).mp first
    obtain ⟨after, rest, finish⟩ := ih represented.symm
    exact ⟨after, .cons advance rest, finish⟩

private theorem path_realize (names : Handoff.Names) {stage after : Stage}
    {events : List Zipper.Event} (path : (system names).Path events stage after) :
    Zipper.system.Path events (cut names stage) (cut names after) := by
  induction path with
  | nil => exact .nil _
  | cons first tail ih => exact .cons ((step_iff names _ _ _).mpr ⟨_, first, rfl⟩) ih

/-- Every partitioned prefix has its exact event list and complete represented endpoint. -/
theorem path_iff (names : Handoff.Names) (stage : Stage) (events : List Zipper.Event)
    (next : Zipper.Cut) :
    Zipper.system.Path events (cut names stage) next ↔
      ∃ after, (system names).Path events stage after ∧ next = cut names after :=
  ⟨path_lift names, fun ⟨_, path, equation⟩ => equation ▸ path_realize names path⟩

/-- Raw occurrence words lift without guessing or discarding the resolved names. -/
theorem raw_path_iff (names : Handoff.Names) (stage : Stage) (word : List Action)
    (next : State) :
    Scoped.system.Path word (cut names stage).erase next ↔
      ∃ events after, events.map Zipper.Event.action = word ∧
        (system names).Path events stage after ∧ next = (cut names after).erase := by
  rw [Zipper.zip_path_iff]
  constructor
  · rintro ⟨events, finish, wordEq, path, endpoint⟩
    obtain ⟨after, stagePath, represented⟩ := (path_iff names _ _ _).mp path
    exact ⟨events, after, wordEq, stagePath, by rw [represented] at endpoint; exact endpoint.symm⟩
  · rintro ⟨events, after, wordEq, path, endpoint⟩
    exact ⟨events, cut names after, wordEq, path_realize names path, endpoint.symm⟩

private theorem acknowledged_path_iff (names : Handoff.Names) (events : List Zipper.Event)
    (after : Stage) :
    (system names).Path events .acknowledged after ↔ events = [] ∧ after = .acknowledged := by
  constructor
  · intro path
    cases path with
    | nil => exact ⟨rfl, rfl⟩
    | cons first tail => cases first
  · rintro ⟨rfl, rfl⟩; exact .nil _

private theorem worked_path_iff (names : Handoff.Names) (events : List Zipper.Event)
    (after : Stage) :
    (system names).Path events .worked after ↔
      (events = [] ∧ after = .worked) ∨
        (events = [ackEvent names] ∧ after = .acknowledged) := by
  constructor
  · intro path
    cases path with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | cons first tail =>
      cases first
      obtain ⟨rfl, rfl⟩ := (acknowledged_path_iff names _ _).mp tail
      exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .nil _
    · exact .cons .ack (.nil _)

private theorem received_path_iff (names : Handoff.Names) (events : List Zipper.Event)
    (after : Stage) :
    (system names).Path events .received after ↔
      (events = [] ∧ after = .received) ∨
        (events = [workEvent] ∧ after = .worked) ∨
          (events = [workEvent, ackEvent names] ∧ after = .acknowledged) := by
  constructor
  · intro path
    cases path with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | cons first tail =>
      cases first
      rcases (worked_path_iff names _ _).mp tail with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .nil _
    · exact .cons .work (.nil _)
    · exact .cons .work (.cons .ack (.nil _))

/-- These four prefixes exhaust the closed protocol, including the empty prefix. -/
theorem path_offered_iff (names : Handoff.Names) (events : List Zipper.Event) (after : Stage) :
    (system names).Path events .offered after ↔
      (events = [] ∧ after = .offered) ∨
        (events = [sendEvent names] ∧ after = .received) ∨
          (events = [sendEvent names, workEvent] ∧ after = .worked) ∨
            (events = [sendEvent names, workEvent, ackEvent names] ∧ after = .acknowledged) := by
  constructor
  · intro path
    cases path with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | cons first tail =>
      cases first
      rcases (received_path_iff names _ _).mp tail with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .nil _
    · exact .cons .send (.nil _)
    · exact .cons .send (.cons .work (.nil _))
    · exact .cons .send (.cons .work (.cons .ack (.nil _)))

theorem round_trip (names : Handoff.Names) :
    Zipper.system.Path [sendEvent names, workEvent, ackEvent names]
      (cut names .offered) (cut names .acknowledged) :=
  path_realize names (.cons .send (.cons .work (.cons .ack (.nil _))))

theorem raw_round_trip (names : Handoff.Names) :
    Scoped.system.Path [.communicate ⟨0⟩ ⟨0⟩, .silent ⟨0⟩, .communicate ⟨1⟩ ⟨1⟩]
      (source names).initial (cut names .acknowledged).erase := by
  simpa [initial_erase, sendEvent, workEvent, ackEvent, Zipper.Event.action] using
    Zipper.erase_path (round_trip names)

theorem path_offered_length (names : Handoff.Names) {events : List Zipper.Event}
    {next : Zipper.Cut} (path : Zipper.system.Path events (cut names .offered) next) :
    events.length ≤ 3 := by
  obtain ⟨after, stagePath, _⟩ := (path_iff names _ _ _).mp path
  rcases (path_offered_iff names _ _).mp stagePath with
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp

theorem raw_path_offered_length (names : Handoff.Names) {word : List Action} {next : State}
    (path : Scoped.system.Path word (source names).initial next) : word.length ≤ 3 := by
  rw [← initial_erase] at path
  obtain ⟨events, after, wordEq, stagePath, _⟩ := (raw_path_iff names _ _ _).mp path
  have bound := path_offered_length names (path_realize names stagePath)
  simpa only [← wordEq, List.length_map] using bound

theorem cut_known (names : Handoff.Names) (stage : Stage) : (cut names stage).erase.Known := by
  have offered : (cut names .offered).erase.Known := by
    rw [initial_erase]; exact (source names).initial_known
  have received := (((offered_step_iff names _ _).mpr ⟨rfl, rfl⟩).erase).known offered
  have worked := (((received_step_iff names _ _).mpr ⟨rfl, rfl⟩).erase).known received
  have acknowledged := (((worked_step_iff names _ _).mpr ⟨rfl, rfl⟩).erase).known worked
  cases stage
  · exact offered
  · exact received
  · exact worked
  · exact acknowledged

/-- During work the owner is in the real silent closure environment. -/
theorem received_owner_site (names : Handoff.Names) :
    ∃ body : Process 2, ∃ env : Environment 2,
      (cut names .received).peer = {.silent ⟨0⟩ body env} ∧
        env 0 = names.owner ∧ (expose body env).offers = {.output ⟨1⟩ names.owner names.owner} := by
  exact ⟨acknowledging, holder names, rfl, rfl, by
    simp [acknowledging, expose, State.pending, State.offers, Closure.offer,
      holder, listener, Environment.extend]⟩

theorem acknowledged_owner_offer (names : Handoff.Names) :
    (cut names .acknowledged).erase.offers = {.output ⟨2⟩ names.owner names.owner} := by
  simp [cut, Zipper.Cut.erase, State.offers, Closure.offer, holder, listener, Environment.extend]

theorem cut_injective (names : Handoff.Names) : Function.Injective (cut names) := by
  intro left right equation
  have ranks := congrArg (fun c => c.erase.rank) equation
  cases left <;> cases right <;> first
    | rfl
    | simp [cut, receivedCut, workedCut, Zipper.Cut.erase, State.rank, State.prefixes,
        Closure.prefixes, Process.prefixes, awaiting, retained, working, acknowledging] at ranks

end Minerva.Process.Scoped.AcknowledgedHandoff

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.Stage' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.Stage

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.source' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.source

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.receivedCut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.receivedCut

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.workedCut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.workedCut

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.cut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.cut

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.sendEvent' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.sendEvent

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.workEvent' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.workEvent

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.ackEvent' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.ackEvent

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.Advance' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.Advance

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.system' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.system

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.initial_erase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.initial_erase

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.offered_step_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.offered_step_iff

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.received_step_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.received_step_iff

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.worked_step_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.worked_step_iff

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.wrong_ack_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.wrong_ack_terminal

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.wrong_ack_blocked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.wrong_ack_blocked

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.received_worked_known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.received_worked_known

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.allocation_history' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.allocation_history

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.enabled_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.enabled_iff

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.terminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.terminal_iff

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.acknowledged_blocked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.acknowledged_blocked

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.acknowledged_not_finished' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.acknowledged_not_finished

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.step_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.step_iff

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.offered_local_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.offered_local_terminal

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.path_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.path_iff

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.raw_path_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.raw_path_iff

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.path_offered_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.path_offered_iff

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.round_trip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.round_trip

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.raw_round_trip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.raw_round_trip

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.path_offered_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.path_offered_length

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.raw_path_offered_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.raw_path_offered_length

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.cut_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.cut_known

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.received_owner_site' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.received_owner_site

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.acknowledged_owner_offer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.acknowledged_owner_offer

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoff.cut_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoff.cut_injective
