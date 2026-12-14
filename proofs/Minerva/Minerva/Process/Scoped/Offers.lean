import Minerva.Process.Scoped.Basic
import MinervaOrder.SpineProgress

/-!
# Immediate readiness of finite synchronous sources

Offers retain resolved channel identities but omit guarded continuations.
They determine current readiness, not readiness after an arbitrary execution.
-/

namespace Minerva.Process.Scoped

inductive Offer
  | silent (id : SilentId)
  | output (id : OutputId) (subject payload : Origin)
  | input (id : InputId) (subject : Origin)
  deriving DecidableEq

def Closure.offer : Closure → Offer
  | .silent id _ _ => .silent id
  | .output id subject payload _ env => .output id (env subject) (env payload)
  | .input id subject _ env => .input id (env subject)

def State.offers (state : State) : Finset Offer :=
  (state.active.map Closure.offer).toFinset

def Offer.isSilent : Offer → Bool
  | .silent _ => true
  | _ => false

def Offer.matches : Offer → Offer → Bool
  | .output _ subject _, .input _ receiver => decide (subject = receiver)
  | _, _ => false

def State.enabled (state : State) : Bool :=
  decide ((∃ offer ∈ state.offers, offer.isSilent = true) ∨
    ∃ output ∈ state.offers, ∃ input ∈ state.offers, output.matches input = true)

inductive Readiness
  | finished
  | enabled
  | blocked
  deriving DecidableEq

def State.readiness (state : State) : Readiness :=
  if state.offers = ∅ then .finished else if state.enabled then .enabled else .blocked

@[simp] theorem State.mem_offers {state : State} {offer : Offer} :
    offer ∈ state.offers ↔ ∃ closure ∈ state.active, closure.offer = offer := by
  simp [offers]

@[simp] theorem State.offers_empty {state : State} : state.offers = ∅ ↔ state.active = 0 := by
  simp [offers]

@[simp] theorem State.offers_merge (left right : State) :
    (left.merge right).offers = left.offers ∪ right.offers := by
  simp [offers, merge]

private theorem silent_step {state : State} {n : ℕ} (id : SilentId)
    (body : Process n) (env : Environment n)
    (member : Closure.silent id body env ∈ state.active) :
    ∃ action next, Step state action next := by
  obtain ⟨rest, equation⟩ := Multiset.exists_cons_of_mem member
  refine ⟨.silent id, (expose body env).merge ⟨rest, state.allocated⟩, ?_⟩
  convert Step.silent id body env ⟨rest, state.allocated⟩ using 1
  cases state
  simp_all [State.merge, State.pending]

private theorem communication_step {state : State} {n m : ℕ} (output : OutputId)
    (input : InputId) (subject payload : Fin n) (receiver : Fin m)
    (left : Process n) (right : Process (m + 1))
    (sender : Environment n) (recipient : Environment m)
    (output_mem : Closure.output output subject payload left sender ∈ state.active)
    (input_mem : Closure.input input receiver right recipient ∈ state.active)
    (compatible : sender subject = recipient receiver) :
    ∃ action next, Step state action next := by
  obtain ⟨rest, equation⟩ := Multiset.exists_cons_of_mem output_mem
  have input_rest : Closure.input input receiver right recipient ∈ rest := by
    simpa [equation] using input_mem
  obtain ⟨frame, remaining⟩ := Multiset.exists_cons_of_mem input_rest
  refine ⟨.communicate output input,
    ((expose left sender).merge (expose right (recipient.extend (sender payload)))).merge
      ⟨frame, state.allocated⟩, ?_⟩
  convert Step.communicate output input subject payload receiver left right sender recipient
    ⟨frame, state.allocated⟩ compatible using 1
  cases state
  simp_all [State.merge, State.pending]

theorem State.enabled_iff (state : State) :
    state.enabled = true ↔ ∃ action next, Step state action next := by
  simp only [enabled, decide_eq_true_eq]
  constructor
  · rintro (⟨offer, member, silent⟩ | ⟨output, ho, input, hi, compatible⟩)
    · obtain ⟨closure, active, rfl⟩ := State.mem_offers.mp member
      cases closure with
      | silent id body env => exact silent_step id body env active
      | output => simp [Closure.offer, Offer.isSilent] at silent
      | input => simp [Closure.offer, Offer.isSilent] at silent
    · obtain ⟨sender, sender_active, rfl⟩ := State.mem_offers.mp ho
      obtain ⟨recipient, recipient_active, rfl⟩ := State.mem_offers.mp hi
      cases sender with
      | silent => simp [Closure.offer, Offer.matches] at compatible
      | input => simp [Closure.offer, Offer.matches] at compatible
      | output output subject payload left env =>
        cases recipient with
        | silent => simp [Closure.offer, Offer.matches] at compatible
        | output => simp [Closure.offer, Offer.matches] at compatible
        | input input receiver right env' =>
          exact communication_step output input subject payload receiver left right env env'
            sender_active recipient_active (by simpa [Closure.offer, Offer.matches] using compatible)
  · rintro ⟨action, next, step⟩
    cases step with
    | silent id body env frame =>
      exact Or.inl ⟨.silent id, by simp [State.offers, State.merge, State.pending, Closure.offer], rfl⟩
    | communicate output input subject payload receiver left right sender recipient frame compatible =>
      refine Or.inr ⟨.output output (sender subject) (sender payload), ?_,
        .input input (recipient receiver), ?_, ?_⟩
      · simp [State.offers, State.merge, State.pending, Closure.offer]
      · simp [State.offers, State.merge, State.pending, Closure.offer]
      · simp [Offer.matches, compatible]

theorem State.terminal_iff (state : State) :
    system.Terminal state ↔ state.enabled = false := by
  simp [MinervaOrder.Spine.LTS.Terminal, system, ← Bool.not_eq_true, State.enabled_iff]

theorem State.readiness_finished (state : State) :
    state.readiness = .finished ↔ state.active = 0 := by
  simp [readiness]
  split <;> simp_all

theorem State.readiness_enabled (state : State) :
    state.readiness = .enabled ↔ ∃ action next, Step state action next := by
  rw [← State.enabled_iff]
  by_cases empty : state.offers = ∅
  · simp [readiness, empty, enabled]
  · simp [readiness, empty]

theorem State.readiness_blocked (state : State) :
    state.readiness = .blocked ↔ state.active ≠ 0 ∧ system.Terminal state := by
  rw [State.terminal_iff]
  by_cases empty : state.offers = ∅
  · simp [readiness, empty, State.offers_empty.mp empty]
  · have active : state.active ≠ 0 := by simpa using empty
    simp [readiness, empty, active]

theorem State.enabled_merge (left right : State) :
    (left.merge right).enabled = true ↔ left.enabled = true ∨ right.enabled = true ∨
      (∃ output ∈ left.offers, ∃ input ∈ right.offers, output.matches input = true) ∨
      (∃ output ∈ right.offers, ∃ input ∈ left.offers, output.matches input = true) := by
  simp only [enabled, decide_eq_true_eq, offers_merge, Finset.mem_union]
  simp only [or_and_right, and_or_left, exists_or]
  simp only [or_assoc, or_left_comm, or_comm]

theorem State.mustComplete (state : State) : system.MustComplete state := by
  have bounded : ∀ n, ∀ state : State, state.rank = n → system.MustComplete state := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro state rank
      refine Acc.intro state ?_
      rintro next ⟨action, step⟩
      exact ih next.rank (rank ▸ step.rank_decreases) next rfl
  exact bounded state.rank state rfl

theorem State.terminal_outcome (state : State) :
    ∃ word next, system.Path word state next ∧ word.length ≤ state.rank ∧
      (next.readiness = .finished ∨ next.readiness = .blocked) := by
  obtain ⟨next, reachable, terminal⟩ := state.mustComplete.hasCompletion
  obtain ⟨word, path⟩ := system.reach_iff_path.mp reachable
  refine ⟨word, next, path, path_length path, ?_⟩
  by_cases finished : next.active = 0
  · exact Or.inl ((State.readiness_finished next).mpr finished)
  · exact Or.inr ((State.readiness_blocked next).mpr ⟨finished, terminal⟩)

end Minerva.Process.Scoped

/-- info: 'Minerva.Process.Scoped.State.mem_offers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.State.mem_offers

/-- info: 'Minerva.Process.Scoped.State.offers_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.State.offers_empty

/-- info: 'Minerva.Process.Scoped.State.offers_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.State.offers_merge

/-- info: 'Minerva.Process.Scoped.State.enabled_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.State.enabled_iff

/-- info: 'Minerva.Process.Scoped.State.terminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.State.terminal_iff

/-- info: 'Minerva.Process.Scoped.State.readiness_finished' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.State.readiness_finished

/-- info: 'Minerva.Process.Scoped.State.readiness_enabled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.State.readiness_enabled

/-- info: 'Minerva.Process.Scoped.State.readiness_blocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.State.readiness_blocked

/-- info: 'Minerva.Process.Scoped.State.enabled_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.State.enabled_merge

/-- info: 'Minerva.Process.Scoped.State.mustComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.State.mustComplete

/-- info: 'Minerva.Process.Scoped.State.terminal_outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.State.terminal_outcome
