import Minerva.Process.Scoped.Assembly
import Minerva.Process.Scoped.Handoff
import Minerva.Process.Scoped.CompletionLedger

set_option autoImplicit false

/-! Two received-name acknowledgements in one finite admitted source.
The second contact is dormant syntax, exposed by the first acknowledgement.
The first retained owner output survives. Admission is exact source reachability,
and all reachable offers satisfy the semantic channel completion profile.
The conservative `Completion.Valid` checker and native authority remain distinct. -/

namespace Minerva.Process.Scoped.SerialAcknowledgedHandoff

open MinervaOrder.Spine

structure Names where
  first : Handoff.Names
  second : Handoff.Names
  channel_channel : first.channel ≠ second.channel
  channel_owner : first.channel ≠ second.owner
  owner_channel : first.owner ≠ second.channel
  owner_owner : first.owner ≠ second.owner

def contactNames (names : Names) (i : Fin 2) : Handoff.Names :=
  if i.val = 0 then names.first else names.second

/-- Only the two channel rendezvous pairs are protected completion occurrences. -/
def completionPorts (names : Names) : Completion.Ports 2 := fun i =>
  if i.val = 0 then ⟨names.first.channel, ⟨0⟩, ⟨0⟩⟩
  else ⟨names.second.channel, ⟨3⟩, ⟨2⟩⟩

def interface (names : Names) : Environment 4 := fun i =>
  match i.val with
  | 0 => names.first.channel
  | 1 => names.first.owner
  | 2 => names.second.channel
  | _ => names.second.owner

private theorem interface_injective (names : Names) : Function.Injective (interface names) := by
  intro i j equal
  fin_cases i <;> fin_cases j <;> dsimp [interface] at equal
  all_goals first
    | rfl
    | exact False.elim (names.first.separate equal)
    | exact False.elim (names.first.separate equal.symm)
    | exact False.elim (names.second.separate equal)
    | exact False.elim (names.second.separate equal.symm)
    | exact False.elim (names.channel_channel equal)
    | exact False.elim (names.channel_channel equal.symm)
    | exact False.elim (names.channel_owner equal)
    | exact False.elim (names.channel_owner equal.symm)
    | exact False.elim (names.owner_channel equal)
    | exact False.elim (names.owner_channel equal.symm)
    | exact False.elim (names.owner_owner equal)
    | exact False.elim (names.owner_owner equal.symm)

private def retained0 : Process 5 := .output ⟨2⟩ 0 0 .zero
private def retained1 : Process 6 := .output ⟨5⟩ 0 0 .zero
private def awaiting1 : Process 5 := .input ⟨3⟩ 4 retained1
private def offered1 : Process 5 := .output ⟨3⟩ 3 4 awaiting1
private def afterAck0 : Process 5 := .parallel retained0 offered1
private def awaiting0 : Process 4 := .input ⟨1⟩ 1 afterAck0
private def acknowledging1 : Process 6 := .output ⟨4⟩ 0 0 .zero
private def working1 : Process 6 := .silent ⟨1⟩ acknowledging1
private def listening1 : Process 5 := .input ⟨2⟩ 3 working1
private def acknowledging0 : Process 5 := .output ⟨1⟩ 0 0 listening1
private def working0 : Process 5 := .silent ⟨0⟩ acknowledging0

def component : Process 4 := .output ⟨0⟩ 0 1 awaiting0
def peer : Process 4 := .input ⟨0⟩ 0 working0

private theorem admitted (names : Names) : Assembly.Valid (interface names) component peer where
  public_injective := interface_injective names
  prefixes_unique := by decide
  origins_unique := by decide
  public_private := by
    change Disjoint (Assembly.publicOrigins (interface names)) 0
    refine Multiset.disjoint_left.mpr ?_
    intro origin _ absent
    simp at absent

def source (names : Names) : Source := Assembly.source (interface names) component peer (admitted names)

inductive Stage
  | offered0 | received0 | worked0 | offered1 | received1 | worked1 | acknowledged
  deriving DecidableEq

private def history (names : Names) : Multiset Origin := Assembly.publicOrigins (interface names)
private def bound0 (names : Names) : Environment 5 := (interface names).extend names.first.owner
private def bound1 (names : Names) : Environment 6 := (bound0 names).extend names.second.owner

private theorem bound0_channel1 (names : Names) : bound0 names 3 = names.second.channel := rfl
private theorem bound0_owner1 (names : Names) : bound0 names 4 = names.second.owner := rfl
private theorem bound0_zero (names : Names) : bound0 names 0 = names.first.owner := rfl
private theorem bound1_zero (names : Names) : bound1 names 0 = names.second.owner := rfl

def cut (names : Names) : Stage → Zipper.Cut
  | .offered0 => Assembly.initialCut (interface names) component peer
  | .received0 =>
    ⟨(expose awaiting0 (interface names)).active, (expose working0 (bound0 names)).active, history names⟩
  | .worked0 =>
    ⟨(expose awaiting0 (interface names)).active, (expose acknowledging0 (bound0 names)).active, history names⟩
  | .offered1 =>
    ⟨(expose afterAck0 (bound0 names)).active, (expose listening1 (bound0 names)).active, history names⟩
  | .received1 =>
    ⟨(expose retained0 (bound0 names)).active + (expose awaiting1 (bound0 names)).active,
      (expose working1 (bound1 names)).active, history names⟩
  | .worked1 =>
    ⟨(expose retained0 (bound0 names)).active + (expose awaiting1 (bound0 names)).active,
      (expose acknowledging1 (bound1 names)).active, history names⟩
  | .acknowledged =>
    ⟨(expose retained0 (bound0 names)).active + (expose retained1 (bound1 names)).active, 0, history names⟩

def sendEvent (names : Names) (i : Fin 2) : Zipper.Event :=
  if i.val = 0 then .send ⟨0⟩ ⟨0⟩ names.first.channel names.first.owner
  else .send ⟨3⟩ ⟨2⟩ names.second.channel names.second.owner

def workEvent (i : Fin 2) : Zipper.Event :=
  if i.val = 0 then .peer (.silent ⟨0⟩) else .peer (.silent ⟨1⟩)

def ackEvent (names : Names) (i : Fin 2) : Zipper.Event :=
  if i.val = 0 then .receive ⟨1⟩ ⟨1⟩ names.first.owner names.first.owner
  else .receive ⟨4⟩ ⟨3⟩ names.second.owner names.second.owner

inductive Advance (names : Names) : Stage → Zipper.Event → Stage → Prop
  | send0 : Advance names .offered0 (sendEvent names 0) .received0
  | work0 : Advance names .received0 (workEvent 0) .worked0
  | ack0 : Advance names .worked0 (ackEvent names 0) .offered1
  | send1 : Advance names .offered1 (sendEvent names 1) .received1
  | work1 : Advance names .received1 (workEvent 1) .worked1
  | ack1 : Advance names .worked1 (ackEvent names 1) .acknowledged

def system (names : Names) : LTS Stage Zipper.Event := ⟨Advance names⟩

def phaseWord (names : Names) : Stage → List Zipper.Event
  | .offered0 => []
  | .received0 => [sendEvent names 0]
  | .worked0 => [sendEvent names 0, workEvent 0]
  | .offered1 => [sendEvent names 0, workEvent 0, ackEvent names 0]
  | .received1 => [sendEvent names 0, workEvent 0, ackEvent names 0, sendEvent names 1]
  | .worked1 => [sendEvent names 0, workEvent 0, ackEvent names 0, sendEvent names 1, workEvent 1]
  | .acknowledged =>
    [sendEvent names 0, workEvent 0, ackEvent names 0, sendEvent names 1, workEvent 1, ackEvent names 1]

def protocolWord (names : Names) : List Zipper.Event := phaseWord names .acknowledged

theorem initial_erase (names : Names) : (cut names .offered0).erase = (source names).initial :=
  (Assembly.source_initial (interface names) component peer (admitted names)).symm

theorem advance_realize (names : Names) {first last : Stage} {event : Zipper.Event}
    (legal : Advance names first event last) : Zipper.Step (cut names first) event (cut names last) := by
  cases legal with
  | send0 =>
      simpa [cut, Assembly.initialCut, component, peer, awaiting0, working0, expose, State.pending, State.merge,
        history, bound0, interface, Environment.extend, sendEvent] using
        Zipper.Step.send ⟨0⟩ ⟨0⟩ (0 : Fin 4) 1 (0 : Fin 4) awaiting0 working0
          (interface names) (interface names) 0 0 (history names) rfl
  | work0 =>
      have legalWork : Scoped.Step ⟨(cut names .received0).peer, (cut names .received0).allocated⟩
          (.silent ⟨0⟩) ⟨(cut names .worked0).peer, (cut names .worked0).allocated⟩ := by
        simpa [cut, working0, acknowledging0, expose, State.pending, State.merge] using
          Scoped.Step.silent ⟨0⟩ acknowledging0 (bound0 names) ⟨0, history names⟩
      exact Zipper.Step.peer legalWork
  | ack0 =>
      simpa [cut, awaiting0, acknowledging0, afterAck0, retained0, offered1, listening1,
        expose, State.pending, State.merge,
        bound0, ackEvent, interface, Environment.extend] using
        Zipper.Step.receive ⟨1⟩ ⟨1⟩ (0 : Fin 5) 0 (1 : Fin 4) listening1 afterAck0
          (bound0 names) (interface names) 0 0 (history names) rfl
  | send1 =>
      simpa [cut, afterAck0, offered1, listening1, awaiting1, working1,
        expose, State.pending, State.merge,
        bound1, sendEvent, bound0_channel1, bound0_owner1, ← Multiset.singleton_add,
        add_comm, add_left_comm, add_assoc] using
        Zipper.Step.send ⟨3⟩ ⟨2⟩ (3 : Fin 5) 4 (3 : Fin 5) awaiting1 working1
          (bound0 names) (bound0 names) (expose retained0 (bound0 names)).active 0 (history names) rfl
  | work1 =>
      have legalWork : Scoped.Step ⟨(cut names .received1).peer, (cut names .received1).allocated⟩
          (.silent ⟨1⟩) ⟨(cut names .worked1).peer, (cut names .worked1).allocated⟩ := by
        simpa [cut, working1, acknowledging1, expose, State.pending, State.merge] using
          Scoped.Step.silent ⟨1⟩ acknowledging1 (bound1 names) ⟨0, history names⟩
      exact Zipper.Step.peer legalWork
  | ack1 =>
      simpa [cut, awaiting1, acknowledging1, retained1, expose, State.pending, State.merge,
        bound1, bound0, ackEvent, interface, Environment.extend, ← Multiset.singleton_add,
        add_comm, add_left_comm, add_assoc] using
        Zipper.Step.receive ⟨4⟩ ⟨3⟩ (0 : Fin 6) 0 (4 : Fin 5) .zero retained1
          (bound1 names) (bound0 names) (expose retained0 (bound0 names)).active 0 (history names) rfl

theorem path_realize (names : Names) {first last : Stage} {events : List Zipper.Event}
    (path : (system names).Path events first last) :
    Zipper.system.Path events (cut names first) (cut names last) := by
  induction path with
  | nil => exact .nil _
  | cons legal rest ih => exact .cons (advance_realize names legal) ih

theorem round_trip (names : Names) : Zipper.system.Path (protocolWord names)
    (cut names .offered0) (cut names .acknowledged) :=
  path_realize names (.cons .send0 (.cons .work0 (.cons .ack0
    (.cons .send1 (.cons .work1 (.cons .ack1 (.nil _)))))))

private theorem component_terminal (names : Names) (stage : Stage) :
    Scoped.system.Terminal ⟨(cut names stage).component, (cut names stage).allocated⟩ := by
  rw [State.terminal_iff]
  cases stage <;>
    simp [cut, Assembly.initialCut, component, awaiting0, afterAck0, retained0, offered1,
      awaiting1, retained1, expose, State.pending, State.merge, State.enabled, State.offers,
      Closure.offer, Offer.isSilent, Offer.matches, bound0_zero, bound0_owner1, names.owner_owner]

private theorem peer_terminal (names : Names) (stage : Stage)
    (not0 : stage ≠ .received0) (not1 : stage ≠ .received1) :
    Scoped.system.Terminal ⟨(cut names stage).peer, (cut names stage).allocated⟩ := by
  rw [State.terminal_iff]
  cases stage <;>
    simp_all [cut, Assembly.initialCut, peer, acknowledging0, listening1, acknowledging1,
      expose, State.pending, State.enabled, State.offers,
      Closure.offer, Offer.isSilent, Offer.matches]

private theorem single_silent_iff {n : Nat} (id : SilentId) (body : Process n)
    (env : Environment n) (allocated : Multiset Origin) (action : Action) (next : State) :
    Scoped.Step ⟨{.silent id body env}, allocated⟩ action next ↔
      action = .silent id ∧ next = (expose body env).merge ⟨0, allocated⟩ := by
  constructor
  · intro legal
    generalize equation : (⟨{.silent id body env}, allocated⟩ : State) = before at legal
    cases legal with
    | silent other continuation environment frame =>
        have member : Closure.silent other continuation environment ∈
            ({.silent id body env} : Multiset Closure) := by
          rw [show ({.silent id body env} : Multiset Closure) =
            ((State.pending (.silent other continuation environment)).merge frame).active from
              congrArg State.active equation]
          simp [State.pending, State.merge]
        simp only [Multiset.mem_singleton] at member
        cases member
        have empty : frame = ⟨0, allocated⟩ := by
          cases frame
          simp_all [State.pending, State.merge]
        exact ⟨rfl, by rw [empty]⟩
    | communicate output input subject value receiver left right sender recipient frame matching =>
        have member : Closure.output output subject value left sender ∈
            ({.silent id body env} : Multiset Closure) := by
          rw [show ({.silent id body env} : Multiset Closure) =
            (((State.pending (.output output subject value left sender)).merge
              (State.pending (.input input receiver right recipient))).merge frame).active from
                congrArg State.active equation]
          simp [State.pending, State.merge]
        simp at member
  · rintro ⟨rfl, rfl⟩
    simpa [State.pending, State.merge] using Scoped.Step.silent id body env ⟨0, allocated⟩

/-- Every raw partitioned move is one of the six supplied source occurrences. -/
theorem step_iff (names : Names) (stage : Stage) (event : Zipper.Event) (next : Zipper.Cut) :
    Zipper.Step (cut names stage) event next ↔
      ∃ after, Advance names stage event after ∧ next = cut names after := by
  constructor
  · intro legal
    generalize equation : cut names stage = before at legal
    cases legal with
    | component localStep =>
        rw [← equation] at localStep
        exact False.elim (component_terminal names stage _ _ localStep)
    | @peer before after action localStep =>
        cases equation
        by_cases first : stage = .received0
        · subst stage
          have real := (single_silent_iff ⟨0⟩ acknowledging0 (bound0 names) (history names) action after).mp
            (by simpa [cut, working0, expose, State.pending] using localStep)
          rcases real with ⟨rfl, rfl⟩
          exact ⟨.worked0, .work0, by simp [cut, acknowledging0, expose, State.merge, State.pending]⟩
        · by_cases second : stage = .received1
          · subst stage
            have real := (single_silent_iff ⟨1⟩ acknowledging1 (bound1 names) (history names) action after).mp
              (by simpa [cut, working1, expose, State.pending] using localStep)
            rcases real with ⟨rfl, rfl⟩
            exact ⟨.worked1, .work1, by simp [cut, acknowledging1, expose, State.merge, State.pending]⟩
          · exact False.elim (peer_terminal names stage first second _ _ localStep)
    | send output input subject value receiver left right sender recipient frame peerFrame allocated matching =>
        have componentEq := congrArg Zipper.Cut.component equation
        have peerEq := congrArg Zipper.Cut.peer equation
        have historyEq := congrArg Zipper.Cut.allocated equation
        have outMember : Closure.output output subject value left sender ∈ (cut names stage).component := by
          rw [componentEq]
          simp
        have inMember : Closure.input input receiver right recipient ∈ (cut names stage).peer := by
          rw [peerEq]
          simp
        cases stage <;>
          dsimp [cut, Assembly.initialCut, component, peer, awaiting0, afterAck0, retained0, offered1,
            awaiting1, retained1, working0, acknowledging0, listening1, working1, acknowledging1,
            expose, State.pending, State.merge] at outMember inMember
        all_goals simp only [Multiset.mem_singleton, Multiset.mem_cons, Multiset.notMem_zero] at outMember inMember
        case offered0 =>
          cases outMember
          cases inMember
          have frameEmpty : frame = 0 := by
            apply (Multiset.cons_inj_right (.output ⟨0⟩ 0 1 awaiting0 (interface names))).mp
            exact componentEq.symm
          have peerEmpty : peerFrame = 0 := by
            apply (Multiset.cons_inj_right (.input ⟨0⟩ 0 working0 (interface names))).mp
            exact peerEq.symm
          have allocatedEq : allocated = history names := by
            simpa [cut, Assembly.initialCut, component, peer, expose, State.pending, history] using historyEq.symm
          subst frame
          subst peerFrame
          subst allocated
          exact ⟨.received0, .send0, rfl⟩
        case offered1 =>
          cases inMember
          rcases outMember with old | current
          · cases old
            change names.first.owner = names.second.channel at matching
            exact False.elim (names.owner_channel matching)
          · cases current
            have frameEq : frame = (expose retained0 (bound0 names)).active := by
              apply (Multiset.cons_inj_right (.output ⟨3⟩ 3 4 awaiting1 (bound0 names))).mp
              change (.output ⟨3⟩ 3 4 awaiting1 (bound0 names)) ::ₘ frame =
                (.output ⟨3⟩ 3 4 awaiting1 (bound0 names)) ::ₘ
                  {(.output ⟨2⟩ 0 0 .zero (bound0 names))}
              exact componentEq.symm.trans (Multiset.cons_swap _ _ 0)
            have peerEmpty : peerFrame = 0 := by
              apply (Multiset.cons_inj_right (.input ⟨2⟩ 3 working1 (bound0 names))).mp
              exact peerEq.symm
            have allocatedEq : allocated = history names := by simpa [cut] using historyEq.symm
            subst frame
            subst peerFrame
            subst allocated
            exact ⟨.received1, .send1, by
              simp [cut, awaiting1, retained1, working1, acknowledging1, expose, State.pending,
                bound1, bound0_owner1, add_comm]⟩
        all_goals cases inMember
    | receive output input subject value receiver left right sender recipient frame peerFrame allocated matching =>
        have componentEq := congrArg Zipper.Cut.component equation
        have peerEq := congrArg Zipper.Cut.peer equation
        have historyEq := congrArg Zipper.Cut.allocated equation
        have outMember : Closure.output output subject value left sender ∈ (cut names stage).peer := by
          rw [peerEq]
          simp
        have inMember : Closure.input input receiver right recipient ∈ (cut names stage).component := by
          rw [componentEq]
          simp
        cases stage <;>
          dsimp [cut, Assembly.initialCut, component, peer, awaiting0, afterAck0, retained0, offered1,
            awaiting1, retained1, working0, acknowledging0, listening1, working1, acknowledging1,
            expose, State.pending, State.merge] at outMember inMember
        all_goals simp only [Multiset.mem_singleton, Multiset.mem_cons, Multiset.notMem_zero] at outMember inMember
        case worked0 =>
          cases outMember
          cases inMember
          have frameEmpty : frame = 0 := by
            apply (Multiset.cons_inj_right (.input ⟨1⟩ 1 afterAck0 (interface names))).mp
            exact componentEq.symm
          have peerEmpty : peerFrame = 0 := by
            apply (Multiset.cons_inj_right (.output ⟨1⟩ 0 0 listening1 (bound0 names))).mp
            exact peerEq.symm
          have allocatedEq : allocated = history names := by simpa [cut] using historyEq.symm
          subst frame
          subst peerFrame
          subst allocated
          exact ⟨.offered1, .ack0, rfl⟩
        case worked1 =>
          cases outMember
          rcases inMember with impossible | current
          · cases impossible
          · cases current
            have frameEq : frame = (expose retained0 (bound0 names)).active := by
              apply (Multiset.cons_inj_right (.input ⟨3⟩ 4 retained1 (bound0 names))).mp
              change (.input ⟨3⟩ 4 retained1 (bound0 names)) ::ₘ frame =
                (.input ⟨3⟩ 4 retained1 (bound0 names)) ::ₘ
                  {(.output ⟨2⟩ 0 0 .zero (bound0 names))}
              exact componentEq.symm.trans (Multiset.cons_swap _ _ 0)
            have peerEmpty : peerFrame = 0 := by
              apply (Multiset.cons_inj_right (.output ⟨4⟩ 0 0 .zero (bound1 names))).mp
              exact peerEq.symm
            have allocatedEq : allocated = history names := by simpa [cut] using historyEq.symm
            subst frame
            subst peerFrame
            subst allocated
            exact ⟨.acknowledged, .ack1, by
              simp [cut, retained1, expose, State.pending, bound1, bound0, Environment.extend,
                add_comm]⟩
        all_goals cases outMember
  · rintro ⟨after, legal, rfl⟩
    exact advance_realize names legal

private theorem path_lift (names : Names) {stage : Stage}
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

/-- Every partitioned prefix retains its exact occurrences and endpoint. -/
theorem path_iff (names : Names) (stage : Stage) (events : List Zipper.Event)
    (next : Zipper.Cut) :
    Zipper.system.Path events (cut names stage) next ↔
      ∃ after, (system names).Path events stage after ∧ next = cut names after :=
  ⟨path_lift names, fun ⟨_, path, equation⟩ => equation ▸ path_realize names path⟩

/-- The full raw reduction relation lifts to the supplied serial phases. -/
theorem raw_path_iff (names : Names) (stage : Stage) (word : List Action)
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

private theorem advance_phaseWord (names : Names) {first last : Stage} {event : Zipper.Event}
    (legal : Advance names first event last) :
    phaseWord names first ++ [event] = phaseWord names last := by
  cases legal <;> rfl

private theorem path_phaseWord (names : Names) {first last : Stage} {events : List Zipper.Event}
    (path : (system names).Path events first last) :
    phaseWord names first ++ events = phaseWord names last := by
  induction path with
  | nil => simp
  | @cons event first middle last events legal rest ih =>
    calc
      phaseWord names first ++ (event :: events) =
          (phaseWord names first ++ [event]) ++ events := by simp
      _ = phaseWord names middle ++ events := by rw [advance_phaseWord names legal]
      _ = phaseWord names last := ih

private theorem phase_path (names : Names) (stage : Stage) :
    (system names).Path (phaseWord names stage) .offered0 stage := by
  cases stage with
  | offered0 => exact .nil _
  | received0 => exact .cons .send0 (.nil _)
  | worked0 => exact .cons .send0 (.cons .work0 (.nil _))
  | offered1 => exact .cons .send0 (.cons .work0 (.cons .ack0 (.nil _)))
  | received1 => exact .cons .send0 (.cons .work0 (.cons .ack0 (.cons .send1 (.nil _))))
  | worked1 => exact .cons .send0 (.cons .work0 (.cons .ack0 (.cons .send1 (.cons .work1 (.nil _)))))
  | acknowledged => exact .cons .send0 (.cons .work0 (.cons .ack0
      (.cons .send1 (.cons .work1 (.cons .ack1 (.nil _))))))

/-- Exactly the seven finite prefixes of this closed source are possible. -/
theorem path_offered_iff (names : Names) (events : List Zipper.Event) (after : Stage) :
    (system names).Path events .offered0 after ↔ events = phaseWord names after := by
  constructor
  · intro path
    simpa [phaseWord] using path_phaseWord names path
  · rintro rfl
    exact phase_path names after

theorem raw_path_offered_iff (names : Names) (word : List Action) (next : State) :
    Scoped.system.Path word (source names).initial next ↔
      ∃ after, word = (phaseWord names after).map Zipper.Event.action ∧
        next = (cut names after).erase := by
  rw [← initial_erase, raw_path_iff]
  constructor
  · rintro ⟨events, after, wordEq, path, endpoint⟩
    exact ⟨after, wordEq.symm.trans (congrArg (List.map Zipper.Event.action)
      ((path_offered_iff names _ _).mp path)), endpoint⟩
  · rintro ⟨after, rfl, endpoint⟩
    exact ⟨phaseWord names after, after, rfl, phase_path names after, endpoint⟩

theorem raw_path_offered_length (names : Names) {word : List Action} {next : State}
    (path : Scoped.system.Path word (source names).initial next) : word.length ≤ 6 := by
  obtain ⟨after, rfl, _⟩ := (raw_path_offered_iff names _ _).mp path
  cases after <;> simp [phaseWord]

theorem raw_round_trip (names : Names) :
    Scoped.system.Path ((protocolWord names).map Zipper.Event.action)
      (source names).initial (cut names .acknowledged).erase :=
  (raw_path_offered_iff names _ _).mpr ⟨.acknowledged, rfl, rfl⟩

theorem terminal_iff (names : Names) (stage : Stage) :
    Zipper.system.Terminal (cut names stage) ↔ stage = .acknowledged := by
  constructor
  · intro terminal
    cases stage with
    | offered0 => exact False.elim (terminal _ _ (advance_realize names .send0))
    | received0 => exact False.elim (terminal _ _ (advance_realize names .work0))
    | worked0 => exact False.elim (terminal _ _ (advance_realize names .ack0))
    | offered1 => exact False.elim (terminal _ _ (advance_realize names .send1))
    | received1 => exact False.elim (terminal _ _ (advance_realize names .work1))
    | worked1 => exact False.elim (terminal _ _ (advance_realize names .ack1))
    | acknowledged => rfl
  · rintro rfl event next legal
    obtain ⟨after, impossible, _⟩ := (step_iff names _ _ _).mp legal
    cases impossible

/-- A terminal raw endpoint requires all six actual source steps. -/
theorem raw_terminal_path (names : Names) {word : List Action} {next : State}
    (path : Scoped.system.Path word (source names).initial next)
    (terminal : Scoped.system.Terminal next) :
    word = (protocolWord names).map Zipper.Event.action ∧
      next = (cut names .acknowledged).erase := by
  obtain ⟨after, wordEq, endpoint⟩ := (raw_path_offered_iff names _ _).mp path
  have final : after = .acknowledged := (terminal_iff names after).mp
    ((Zipper.terminal_iff _).mpr (endpoint ▸ terminal))
  subst after
  exact ⟨wordEq, endpoint⟩

/-- Both contact interfaces were allocated from the initial source; none is reset. -/
theorem allocation_history (names : Names) (stage : Stage) :
    (cut names stage).allocated = names.first.channel ::ₘ names.first.owner ::ₘ
      names.second.channel ::ₘ names.second.owner ::ₘ 0 := by
  cases stage <;>
    simp [cut, Assembly.initialCut, component, peer, expose, State.pending,
      history, Assembly.publicOrigins, interface]

theorem all_names_retained (names : Names) (stage : Stage) :
    names.first.channel ∈ (cut names stage).allocated ∧
    names.first.owner ∈ (cut names stage).allocated ∧
    names.second.channel ∈ (cut names stage).allocated ∧
    names.second.owner ∈ (cut names stage).allocated := by
  rw [allocation_history]
  simp

/-- The first offer remains an actual active closure throughout the second contact. -/
theorem retained_first_offer (names : Names) (stage : Stage)
    (later : stage = .offered1 ∨ stage = .received1 ∨ stage = .worked1 ∨ stage = .acknowledged) :
    Offer.output ⟨2⟩ names.first.owner names.first.owner ∈ (cut names stage).erase.offers := by
  rcases later with rfl | rfl | rfl | rfl <;>
    simp [cut, afterAck0, retained0, offered1, awaiting1, retained1, working1,
      acknowledging1, listening1, expose, State.pending, State.merge, Zipper.Cut.erase,
      State.offers, Closure.offer, bound0_zero]

/-- The next producer and consumer exist below guards before the first send. -/
theorem second_pending (names : Names) :
    Prefix.output ⟨3⟩ ∈ Completion.suspended (cut names .offered0).erase ∧
      Prefix.input ⟨2⟩ ∈ Completion.suspended (cut names .offered0).erase := by
  simp [Completion.suspended, cut, Assembly.initialCut, component, peer, awaiting0, afterAck0,
    retained0, offered1, awaiting1, retained1, working0, acknowledging0, listening1,
    working1, acknowledging1, expose, State.pending, Zipper.Cut.erase,
    State.prefixes, State.frontier, Closure.prefixes, Closure.head, Process.prefixes]

theorem second_not_frontier (names : Names) :
    Prefix.output ⟨3⟩ ∉ (cut names .offered0).erase.frontier ∧
      Prefix.input ⟨2⟩ ∉ (cut names .offered0).erase.frontier := by
  simp [cut, Assembly.initialCut, component, peer, expose, State.pending, Zipper.Cut.erase,
    State.frontier, Closure.head]

/-- First acknowledgement exposes both exact second-contact heads. -/
theorem second_exposed (names : Names) :
    Prefix.output ⟨3⟩ ∈ (cut names .offered1).erase.frontier ∧
      Prefix.input ⟨2⟩ ∈ (cut names .offered1).erase.frontier := by
  simp [cut, afterAck0, retained0, offered1, listening1, expose, State.pending, State.merge,
    Zipper.Cut.erase, State.frontier, Closure.head]

theorem first_retired (names : Names) :
    Prefix.output ⟨0⟩ ∈ consumed ((phaseWord names .offered1).map Zipper.Event.action) ∧
    Prefix.input ⟨0⟩ ∈ consumed ((phaseWord names .offered1).map Zipper.Event.action) ∧
    Prefix.output ⟨1⟩ ∈ consumed ((phaseWord names .offered1).map Zipper.Event.action) ∧
    Prefix.input ⟨1⟩ ∈ consumed ((phaseWord names .offered1).map Zipper.Event.action) ∧
    Prefix.output ⟨0⟩ ∉ (cut names .offered1).erase.prefixes ∧
    Prefix.input ⟨0⟩ ∉ (cut names .offered1).erase.prefixes ∧
    Prefix.output ⟨1⟩ ∉ (cut names .offered1).erase.prefixes ∧
    Prefix.input ⟨1⟩ ∉ (cut names .offered1).erase.prefixes := by
  simp [phaseWord, sendEvent, workEvent, ackEvent, Zipper.Event.action, consumed, Action.consumed,
    cut, afterAck0, retained0, offered1, awaiting1, retained1, listening1, working1,
    acknowledging1, expose, State.pending, State.merge, Zipper.Cut.erase,
    State.prefixes, Closure.prefixes, Process.prefixes]

/-- Source uniqueness, rather than `Completion.Valid`, rules out any retired replay. -/
theorem no_replay (names : Names) {after : State} {word : List Action}
    (path : Scoped.system.Path word (source names).initial after) (output : OutputId)
    (retired : Prefix.output output ∈ consumed word) (input : InputId) (next : State) :
    ¬ Scoped.Step after (.communicate output input) next := by
  intro legal
  have pending : Prefix.output output ∈ after.prefixes :=
    legal.consumed_subset (by simp [Action.consumed])
  exact Multiset.disjoint_left.mp ((source names).run_invariants path).2.2.1 pending retired

/-- Every supplied source occurrence has exactly one frontier/suspended/retired budget. -/
theorem occurrence_budget (names : Names) {after : State} {word : List Action}
    (path : Scoped.system.Path word (source names).initial after) (occurrence : Prefix)
    (present : occurrence ∈ (source names).process.prefixes) :
    after.frontier.count occurrence + (Completion.suspended after).count occurrence +
      (consumed word).count occurrence = 1 := by
  have balance : after.prefixes + consumed word = (source names).process.prefixes := by
    simpa only [Source.initial, expose_prefixes] using path_prefixes path
  have count := (congrArg (Multiset.count occurrence) balance).trans
    (Multiset.count_eq_one_of_mem (source names).prefixes_unique present)
  have split := congrArg (Multiset.count occurrence) (Completion.frontier_suspended after)
  simp only [Multiset.count_add] at count split
  rw [split]
  exact count

theorem final_blocked (names : Names) : (cut names .acknowledged).erase.readiness = .blocked := by
  rw [State.readiness_blocked]
  constructor
  · simp [cut, retained0, retained1, expose, State.pending, Zipper.Cut.erase]
  · exact (Zipper.terminal_iff _).mp ((terminal_iff names .acknowledged).mpr rfl)

theorem final_not_finished (names : Names) :
    (cut names .acknowledged).erase.readiness ≠ .finished := by
  rw [final_blocked]
  decide

/-- A received-name observation; only the actual owner instance is source-reachable. -/
def receivedCut0 (names : Names) (payload : Origin) : Zipper.Cut :=
  ⟨(expose awaiting0 (interface names)).active,
    (expose working0 ((interface names).extend payload)).active, history names⟩

def workedCut0 (names : Names) (payload : Origin) : Zipper.Cut :=
  ⟨(expose awaiting0 (interface names)).active,
    (expose acknowledging0 ((interface names).extend payload)).active, history names⟩

theorem receivedCut0_actual (names : Names) :
    receivedCut0 names names.first.owner = cut names .received0 ∧
      workedCut0 names names.first.owner = cut names .worked0 := ⟨rfl, rfl⟩

theorem received_work (names : Names) (payload : Origin) :
    Zipper.Step (receivedCut0 names payload) (workEvent 0) (workedCut0 names payload) := by
  have legalWork : Scoped.Step
      ⟨(receivedCut0 names payload).peer, (receivedCut0 names payload).allocated⟩
      (.silent ⟨0⟩) ⟨(workedCut0 names payload).peer, (workedCut0 names payload).allocated⟩ := by
    simpa [receivedCut0, workedCut0, working0, acknowledging0, expose, State.pending, State.merge] using
      Scoped.Step.silent ⟨0⟩ acknowledging0 ((interface names).extend payload) ⟨0, history names⟩
  exact Zipper.Step.peer legalWork

/-- A foreign actual received subject cannot complete the owner's first ACK. -/
theorem wrong_ack_terminal (names : Names) (payload : Origin) (wrong : payload ≠ names.first.owner) :
    Zipper.system.Terminal (workedCut0 names payload) := by
  rw [Zipper.terminal_iff, State.terminal_iff]
  simp [workedCut0, awaiting0, acknowledging0, expose, State.pending, Zipper.Cut.erase,
    State.enabled, State.offers, Closure.offer, Offer.isSilent, Offer.matches,
    interface, Environment.extend, wrong]

/-- Every resolved offer, including blocked owner outputs, respects the channel profile. -/
theorem cut_subject_safe (names : Names) (stage : Stage) :
    Completion.State.SubjectSafe (completionPorts names) (cut names stage).erase := by
  cases stage <;>
    simp [Completion.State.SubjectSafe, cut, Assembly.initialCut, component, peer,
      awaiting0, afterAck0, retained0, offered1, awaiting1, retained1, working0,
      acknowledging0, listening1, working1, acknowledging1, expose, State.pending,
      State.merge, Zipper.Cut.erase, State.offers, Closure.offer,
      Completion.AllowedSubject, Completion.MayEqual, completionPorts,
      Fin.forall_fin_succ, interface, bound0_channel1, bound0_owner1, bound0_zero, bound1_zero,
      names.channel_channel, names.owner_channel,
      Ne.symm names.first.separate, Ne.symm names.second.separate,
      Ne.symm names.channel_channel, Ne.symm names.channel_owner]

/-- Safety follows the exact raw reachable cuts, rather than arbitrary received syntax. -/
theorem source_subject_safe (names : Names) :
    Completion.Source.SubjectSafe (completionPorts names) (source names) := by
  intro word after path
  obtain ⟨stage, _, rfl⟩ := (raw_path_offered_iff names word after).mp path
  exact cut_subject_safe names stage

/-- Both designated pairs are present in the same admitted source's full syntax. -/
theorem completion_occurrences_present (names : Names) :
    Completion.OccurrencesPresent (completionPorts names) (source names) := by
  intro contact
  fin_cases contact <;>
    simp [completionPorts, source, Assembly.source,
      Assembly.closePublic_prefixes, component, peer, awaiting0, afterAck0, retained0,
      offered1, awaiting1, retained1, working0, acknowledging0, listening1, working1,
      acknowledging1, Process.prefixes]

/-- Both channel consumers have retired at the blocked final cut. -/
theorem final_collected (names : Names) :
    Completion.Collected (completionPorts names) (cut names .acknowledged).erase := by
  intro contact
  fin_cases contact <;>
    simp [completionPorts, cut, retained0, retained1, expose, State.pending,
      Zipper.Cut.erase, State.prefixes, Closure.prefixes, Process.prefixes]

/-- The generic completion ledger applies to every raw prefix of this exact source. -/
theorem completion_ledger (names : Names) {after : State} {word : List Action}
    (path : Scoped.system.Path word (source names).initial after) (contact : Fin 2) :
    after.frontier.count (.output ((completionPorts names contact).producer)) +
        (Completion.suspended after).count (.output ((completionPorts names contact).producer)) +
        (consumed word).count (.output ((completionPorts names contact).producer)) = 1 ∧
      after.frontier.count (.input ((completionPorts names contact).consumer)) +
        (Completion.suspended after).count (.input ((completionPorts names contact).consumer)) +
        (consumed word).count (.input ((completionPorts names contact).consumer)) = 1 ∧
      word.count (.communicate (completionPorts names contact).producer
          (completionPorts names contact).consumer) =
        (consumed word).count (.output ((completionPorts names contact).producer)) ∧
      word.count (.communicate (completionPorts names contact).producer
          (completionPorts names contact).consumer) =
        (consumed word).count (.input ((completionPorts names contact).consumer)) ∧
      word.count (.communicate (completionPorts names contact).producer
          (completionPorts names contact).consumer) ≤ 1 ∧
      (Prefix.output (completionPorts names contact).producer ∈ consumed word ↔
        Prefix.input (completionPorts names contact).consumer ∈ consumed word) := by
  have present := completion_occurrences_present names
  have safe : Completion.Source.SubjectSafe (completionPorts names) (source names) :=
    source_subject_safe names
  have counts := Completion.Source.SubjectSafe.rendezvous_count safe path contact
  exact ⟨Completion.OccurrencesPresent.producer_budget present path contact,
    Completion.OccurrencesPresent.consumer_budget present path contact,
    counts.1, counts.2.1, counts.2.2,
    Completion.Source.SubjectSafe.port_retired_iff safe path contact⟩

/-- The actual ACK and retained output prevent any single producer for the first owner. -/
theorem first_owner_single_producer_impossible (names : Names)
    (producer : OutputId) (consumer : InputId) :
    ¬ Completion.Source.SubjectSafe
      (fun _ : Fin 1 => ⟨names.first.owner, producer, consumer⟩) (source names) := by
  intro safe
  have ackOffer : Offer.output ⟨1⟩ names.first.owner names.first.owner ∈
      (cut names .worked0).erase.offers := by
    simp [cut, awaiting0, acknowledging0, expose, State.pending, Zipper.Cut.erase,
      State.offers, Closure.offer, bound0_zero]
  have ackAllowed := Completion.State.SubjectSafe.output
    (safe ((raw_path_offered_iff names _ _).mpr ⟨.worked0, rfl, rfl⟩)) ackOffer
  have retainedAllowed := Completion.State.SubjectSafe.output
    (safe ((raw_path_offered_iff names _ _).mpr ⟨.offered1, rfl, rfl⟩))
      (retained_first_offer names .offered1 (Or.inl rfl))
  have ackProducer : (⟨1⟩ : OutputId) = producer :=
    (Completion.AllowedSubject.output_subject_iff ackAllowed (0 : Fin 1)).mpr rfl
  have retainedProducer : (⟨2⟩ : OutputId) = producer :=
    (Completion.AllowedSubject.output_subject_iff retainedAllowed (0 : Fin 1)).mpr rfl
  have impossible := congrArg OutputId.index (ackProducer.trans retainedProducer.symm)
  simp at impossible

end Minerva.Process.Scoped.SerialAcknowledgedHandoff

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.Names' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.Names

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.contactNames' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.contactNames

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.interface' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.interface

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.component' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.component

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.peer' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.peer

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.source

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.Stage' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.Stage

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.cut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.cut

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.sendEvent' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.sendEvent

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.workEvent' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.workEvent

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.ackEvent' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.ackEvent

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.Advance' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.Advance

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.system' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.system

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.phaseWord' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.phaseWord

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.protocolWord' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.protocolWord

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.initial_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.initial_erase

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.advance_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.advance_realize

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.path_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.path_realize

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.round_trip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.round_trip

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.step_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.step_iff

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.path_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.path_iff

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.raw_path_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.raw_path_iff

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.path_offered_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.path_offered_iff

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.raw_path_offered_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.raw_path_offered_iff

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.raw_path_offered_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.raw_path_offered_length

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.raw_round_trip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.raw_round_trip

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.terminal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.terminal_iff

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.raw_terminal_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.raw_terminal_path

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.allocation_history' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.allocation_history

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.all_names_retained' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.all_names_retained

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.retained_first_offer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.retained_first_offer

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.second_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.second_pending

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.second_not_frontier' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.second_not_frontier

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.second_exposed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.second_exposed

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.first_retired' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.first_retired

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.no_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.no_replay

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.occurrence_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.occurrence_budget

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.final_blocked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.final_blocked

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.final_not_finished' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.final_not_finished

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.receivedCut0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.receivedCut0

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.workedCut0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.workedCut0

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.receivedCut0_actual' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.receivedCut0_actual

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.received_work' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.received_work

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.wrong_ack_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.wrong_ack_terminal

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.completionPorts' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.completionPorts

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.cut_subject_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.cut_subject_safe

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.source_subject_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.source_subject_safe

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.completion_occurrences_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.completion_occurrences_present

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.final_collected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.final_collected

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.completion_ledger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.completion_ledger

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoff.first_owner_single_producer_impossible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoff.first_owner_single_producer_impossible
