import Minerva.Process.Scoped.Offers
import Minerva.Process.Scoped.Support

/-!
# A closed finite owner relay

Each communication retires its sending offer and exposes the receiver's offer
with the same payload origin. The final offer remains blocked, not discharged.
Custody here means the unique carrying output of this admitted closed process;
it does not authenticate a native owner or make arbitrary names affine.
-/

namespace Minerva.Process.Scoped.Handoff

structure Names where
  channel : Origin
  owner : Origin
  separate : channel ≠ owner

inductive Stage
  | invocation | residual | collected
  deriving DecidableEq

def retain : Action := .communicate ⟨0⟩ ⟨0⟩

def collect : Action := .communicate ⟨1⟩ ⟨1⟩

private def held : Process 3 := .output ⟨2⟩ 0 0 .zero

private def waiting : Process 2 := .input ⟨1⟩ 1 held

private def returning : Process 2 := .output ⟨1⟩ 1 0 .zero

def source (names : Names) : Source where
  process := .restrict names.channel
    (.parallel (.restrict names.owner (.output ⟨0⟩ 1 0 waiting))
      (.input ⟨0⟩ 0 returning))
  prefixes_unique := by simp [Process.prefixes, waiting, returning, held]
  origins_unique := by simp [Process.origins, waiting, returning, held, names.separate]

private def listener (names : Names) : Environment 1 :=
  Environment.extend Fin.elim0 names.channel

private def holder (names : Names) : Environment 2 :=
  (listener names).extend names.owner

private def history (names : Names) : State := ⟨0, {names.channel, names.owner}⟩

def state (names : Names) : Stage → State
  | .invocation => (source names).initial
  | .residual =>
      ((expose waiting (holder names)).merge (expose returning (holder names))).merge
        (history names)
  | .collected => (expose held ((holder names).extend names.owner)).merge (history names)

private theorem pair_step_iff {n m : ℕ} (output : OutputId) (input : InputId)
    (subject payload : Fin n) (receiver : Fin m) (left : Process n) (right : Process (m + 1))
    (sender : Environment n) (recipient : Environment m) (allocated : Multiset Origin)
    (compatible : sender subject = recipient receiver) (action : Action) (next : State) :
    Step ⟨{.output output subject payload left sender, .input input receiver right recipient},
        allocated⟩ action next ↔
      action = .communicate output input ∧
      next = ((expose left sender).merge (expose right (recipient.extend (sender payload)))).merge
        ⟨0, allocated⟩ := by
  constructor
  · intro step
    generalize equation :
      (⟨{.output output subject payload left sender, .input input receiver right recipient},
        allocated⟩ : State) = before at step
    cases step with
    | silent id body env frame =>
        have member : Closure.silent id body env ∈
            ({.output output subject payload left sender, .input input receiver right recipient} :
              Multiset Closure) := by
          rw [show ({.output output subject payload left sender,
            .input input receiver right recipient} : Multiset Closure) =
              ((State.pending (.silent id body env)).merge frame).active from
                congrArg State.active equation]
          simp [State.pending, State.merge]
        simp at member
    | communicate out inp subj value recv l r send receive frame matchChannels =>
        have active := congrArg State.active equation
        dsimp only at active
        have outMember : Closure.output out subj value l send ∈
            ({.output output subject payload left sender, .input input receiver right recipient} :
              Multiset Closure) := by
          rw [active]; simp [State.pending, State.merge]
        have inMember : Closure.input inp recv r receive ∈
            ({.output output subject payload left sender, .input input receiver right recipient} :
              Multiset Closure) := by
          rw [active]; simp [State.pending, State.merge]
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at outMember inMember
        rcases outMember with outEq | impossible
        · cases outEq
          rcases inMember with impossible | inEq
          · cases impossible
          · cases inEq
            have frameEq : frame = ⟨0, allocated⟩ := by
              cases frame with
              | mk closures origins =>
                simp_all [State.pending, State.merge]
            exact ⟨rfl, by rw [frameEq]⟩
        · cases impossible
  · rintro ⟨rfl, rfl⟩
    simpa [State.pending, State.merge] using
      Step.communicate output input subject payload receiver left right sender recipient
        ⟨0, allocated⟩ compatible

theorem retain_iff (names : Names) (action : Action) (next : State) :
    Step (state names .invocation) action next ↔
      action = retain ∧ next = state names .residual := by
  simpa [state, source, Source.initial, expose, State.pending, State.merge,
    waiting, returning, holder, listener, history, retain, Environment.extend,
    Multiset.singleton_add, Multiset.cons_swap, ← Multiset.cons_zero] using
    pair_step_iff ⟨0⟩ ⟨0⟩ (1 : Fin 2) 0 (0 : Fin 1) waiting returning
      (holder names) (listener names) {names.channel, names.owner} rfl action next

theorem collect_iff (names : Names) (action : Action) (next : State) :
    Step (state names .residual) action next ↔
      action = collect ∧ next = state names .collected := by
  simpa [state, expose, State.pending, State.merge, waiting, returning,
    history, collect, held, holder, listener, Environment.extend, Multiset.singleton_add, Multiset.cons_swap, ← Multiset.cons_zero] using
    pair_step_iff ⟨1⟩ ⟨1⟩ (1 : Fin 2) 0 (1 : Fin 2) .zero held
      (holder names) (holder names) {names.channel, names.owner} rfl action next

theorem collected_blocked (names : Names) :
    (state names .collected).readiness = .blocked := by
  simp [state, held, expose, history, State.merge, State.pending,
    State.readiness, State.enabled, State.offers, Closure.offer, Offer.isSilent, Offer.matches]

inductive Advance : Stage → Action → Stage → Prop
  | retain : Advance .invocation retain .residual
  | collect : Advance .residual collect .collected

theorem step_iff (names : Names) (stage : Stage) (action : Action) (next : State) :
    Step (state names stage) action next ↔
      ∃ after, Advance stage action after ∧ next = state names after := by
  cases stage with
  | invocation =>
      rw [retain_iff]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨_, .retain, rfl⟩
      · rintro ⟨after, advance, rfl⟩; cases advance; exact ⟨rfl, rfl⟩
  | residual =>
      rw [collect_iff]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨_, .collect, rfl⟩
      · rintro ⟨after, advance, rfl⟩; cases advance; exact ⟨rfl, rfl⟩
  | collected =>
      constructor
      · intro step
        have blocked := (State.readiness_blocked _).mp (collected_blocked names)
        exact False.elim (blocked.2 action next step)
      · rintro ⟨after, advance, _⟩; cases advance

def carrying (owner : Origin) : Offer → Bool
  | .output _ _ payload => decide (payload = owner)
  | _ => false

def ownerOffer (names : Names) : Stage → Offer
  | .invocation => .output ⟨0⟩ names.channel names.owner
  | .residual => .output ⟨1⟩ names.channel names.owner
  | .collected => .output ⟨2⟩ names.owner names.owner

theorem unique_owner_offer (names : Names) (stage : Stage) :
    ((state names stage).active.map Closure.offer).filter (fun offer => carrying names.owner offer = true) =
      {ownerOffer names stage} := by
  cases stage <;>
    simp [state, source, Source.initial, expose, State.pending, State.merge,
      waiting, returning, held, holder, listener, history, Environment.extend,
      Closure.offer, carrying, ownerOffer, Multiset.filter_singleton] <;> rfl

theorem allocation_history (names : Names) (stage : Stage) :
    (state names stage).allocated = {names.channel, names.owner} := by
  cases stage <;>
    simp [state, source, Source.initial, expose, State.pending, State.merge,
      waiting, returning, held, history]

theorem state_injective (names : Names) : Function.Injective (state names) := by
  intro left right equation
  have ranks := congrArg State.rank equation
  cases left <;> cases right <;> first
    | rfl
    | simp [state, source, Source.initial, expose, State.pending, State.merge,
        waiting, returning, held, history, State.rank, State.prefixes,
        Process.prefixes, Closure.prefixes] at ranks

theorem round_trip (names : Names) :
    system.Path [retain, collect] (source names).initial (state names .collected) :=
  .cons ((retain_iff names _ _).mpr ⟨rfl, rfl⟩)
    (.cons ((collect_iff names _ _).mpr ⟨rfl, rfl⟩) (.nil _))

theorem path_state (names : Names) {stage : Stage} {word : List Action} {next : State}
    (path : system.Path word (state names stage) next) :
    ∃ after, next = state names after := by
  generalize equation : state names stage = before at path
  induction path generalizing stage with
  | nil => exact ⟨stage, equation.symm⟩
  | cons first tail ih =>
      rw [← equation] at first
      obtain ⟨middle, _, represented⟩ := (step_iff names _ _ _).mp first
      exact ih represented.symm

theorem path_invariant (names : Names) {word : List Action} {next : State}
    (path : system.Path word (source names).initial next) :
    ∃ stage, next = state names stage ∧
      (next.active.map Closure.offer).filter (fun offer => carrying names.owner offer = true) =
        {ownerOffer names stage} ∧
      next.allocated = {names.channel, names.owner} ∧ next.Known := by
  obtain ⟨stage, equation⟩ := path_state names (stage := .invocation) path
  refine ⟨stage, equation, ?_, ?_, (source names).run_known path⟩
  · rw [equation]; exact unique_owner_offer names stage
  · rw [equation]; exact allocation_history names stage

end Minerva.Process.Scoped.Handoff

/-- info: 'Minerva.Process.Scoped.Handoff.retain_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Handoff.retain_iff

/-- info: 'Minerva.Process.Scoped.Handoff.collect_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Handoff.collect_iff

/-- info: 'Minerva.Process.Scoped.Handoff.collected_blocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Handoff.collected_blocked

/-- info: 'Minerva.Process.Scoped.Handoff.step_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Handoff.step_iff

/-- info: 'Minerva.Process.Scoped.Handoff.unique_owner_offer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Handoff.unique_owner_offer

/-- info: 'Minerva.Process.Scoped.Handoff.allocation_history' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Handoff.allocation_history

/-- info: 'Minerva.Process.Scoped.Handoff.state_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Handoff.state_injective

/-- info: 'Minerva.Process.Scoped.Handoff.round_trip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Handoff.round_trip

/-- info: 'Minerva.Process.Scoped.Handoff.path_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Handoff.path_state

/-- info: 'Minerva.Process.Scoped.Handoff.path_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Handoff.path_invariant
