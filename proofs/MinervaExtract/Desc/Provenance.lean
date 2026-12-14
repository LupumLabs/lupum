import Desc.Trace

open Aeneas Aeneas.Std Result
open affectio

namespace Desc

/-- Receipts retain the source tag and both actual protocol endpoints. -/
def receipt (step : desc.Step) (bit : Bool) (before after : desc.State) : desc.Packet :=
  { value := bit, view := after,
    witness := { before := before.epoch, after := after.epoch, bit, tag := step.tag } }

def AppendTransition (before : desc.State) (bit : Bool) (after : desc.State) : Prop :=
  after.key = before.key ∧ after.live = before.live ∧
    after.prefix.val = before.prefix.val ++ [bit] ∧
    after.epoch.val = before.epoch.val + 1 ∧ after.allowance.val + 1 = before.allowance.val

theorem AppendTransition.replay {before after : desc.State} {bit : Bool}
    (h : AppendTransition before bit after) {events : List desc.Event}
    (hevents : writeBits events = [bit]) : FaultReplay before after events := by
  refine ⟨h.1, h.2.1, by simpa [hevents] using h.2.2.1, ?_, ?_⟩
  · simp only [hevents, List.foldl_cons, List.foldl_nil]
    apply UScalar.eq_of_val_eq
    have hbound : after.epoch.val ≤ U64.max := by scalar_tac
    have he := h.2.2.2.1
    change after.epoch.val = min (UScalar.max .U64) (before.epoch.val + 1) % 2 ^ 64
    have hm : UScalar.max .U64 = U64.max := by simp [U64.max]
    rw [hm, ← he, Nat.min_eq_right hbound, Nat.mod_eq_of_lt (by scalar_tac)]
  · simp only [hevents, List.foldl_cons, List.foldl_nil]
    apply UScalar.eq_of_val_eq
    have ha := h.2.2.2.2
    have hbound : after.allowance.val ≤ U64.max := by scalar_tac
    have heq : before.allowance.val - 1 = after.allowance.val := by omega
    change after.allowance.val = max 0 (before.allowance.val - 1) % 2 ^ 64
    rw [heq, Nat.max_eq_right (Nat.zero_le _), Nat.mod_eq_of_lt (by scalar_tac)]

def RefusalTrace (step : desc.Step) (bit : Bool) (before after : desc.State)
    (events : List desc.Event) (outcome : desc.Outcome) : Prop :=
  outcome.tag = .Refusal ∧ outcome.history.val = [receipt step bit before after] ∧
    outcome.resource = some after ∧ outcome.trace.val = events

/-- The protocol relation retains pre-action refusal and post-action fault separately. -/
def PrimitiveTrace (step : desc.Step) (env : Slice Bool) (prior : desc.Packet)
    (before : desc.State) (result : desc.StepResult) : Prop :=
  ∃ bit, desc.read step.term env prior before = ok bit ∧
    if before.allowance = 0#u64 then
      ∃ outcome, result = .Stopped outcome ∧
        RefusalTrace step bit before before [.RefuseAllowance] outcome
    else if before.epoch = core.num.U64.MAX then
      ∃ outcome, result = .Stopped outcome ∧
        RefusalTrace step bit before before [.RefuseEpoch] outcome
    else
      ∃ after, AppendTransition before bit after ∧
        match step.kind with
        | .Append => result = .Returned (receipt step bit before after) after
        | .RefuseAfterAppend => ∃ outcome, result = .Stopped outcome ∧
            RefusalTrace step bit before after [.Write before.key bit, .RefuseDomain] outcome
        | .FaultAfterAppend => ∃ outcome, result = .Stopped outcome ∧
            outcome.tag = .Fault ∧ outcome.history.val = [] ∧ outcome.resource = none ∧
            outcome.trace.val = [.Write before.key bit, .Fault]

theorem PrimitiveTrace.returned {step : desc.Step} {env : Slice Bool} {prior packet : desc.Packet}
    {before after : desc.State} (h : PrimitiveTrace step env prior before (.Returned packet after)) :
    step.kind = .Append ∧ ∃ bit, desc.read step.term env prior before = ok bit ∧
      AppendTransition before bit after ∧ packet = receipt step bit before after := by
  obtain ⟨bit, hread, h⟩ := h
  split at h
  · obtain ⟨_, h, _⟩ := h
    cases h
  · split at h
    · obtain ⟨_, h, _⟩ := h
      cases h
    · obtain ⟨next, ht, h⟩ := h
      cases hk : step.kind with
      | Append =>
        simp only [hk] at h
        cases h
        exact ⟨rfl, bit, hread, ht, rfl⟩
      | RefuseAfterAppend | FaultAfterAppend =>
        simp only [hk] at h
        obtain ⟨_, h, _⟩ := h
        cases h

/-- Evaluation writes one resource and cannot silently perform store-level close. -/
def EventAt (key : Std.Usize) : desc.Event → Prop
  | .Write written _ => written = key
  | .Close _ _ => False
  | _ => True

theorem PrimitiveTrace.stopped_observations {step : desc.Step} {env : Slice Bool}
    {prior : desc.Packet} {before : desc.State} {outcome : desc.Outcome}
    (h : PrimitiveTrace step env prior before (.Stopped outcome)) :
    (∀ packet ∈ outcome.history.val, packet.view.key = before.key ∧
      packet.witness.tag = step.tag ∧ packet.value = packet.witness.bit) ∧
    ∀ event ∈ outcome.trace.val, EventAt before.key event := by
  obtain ⟨bit, _, h⟩ := h
  split at h
  · obtain ⟨_, heq, _, hh, _, ht⟩ := h
    cases heq
    simp [hh, ht, receipt, EventAt]
  · split at h
    · obtain ⟨_, heq, _, hh, _, ht⟩ := h
      cases heq
      simp [hh, ht, receipt, EventAt]
    · obtain ⟨after, ha, h⟩ := h
      cases hk : step.kind with
      | Append => simp [hk] at h
      | RefuseAfterAppend =>
        simp only [hk] at h
        obtain ⟨_, heq, _, hh, _, ht⟩ := h
        cases heq
        simp [hh, ht, receipt, EventAt, ha.1]
      | FaultAfterAppend =>
        simp only [hk] at h
        obtain ⟨_, heq, _, hh, _, ht⟩ := h
        cases heq
        simp [hh, ht, EventAt]

/-- Fault state remains private; returning a state here does not return authority. -/
def TerminalState (before : desc.State) (stopped : Option desc.Outcome) (after : desc.State) : Prop :=
  match stopped with
  | none => after = before
  | some outcome =>
    match outcome.resource with
    | some returned => after = returned
    | none => FaultReplay before after outcome.trace.val

theorem TerminalState.unique {before left right : desc.State} {stopped : Option desc.Outcome}
    (hl : TerminalState before stopped left) (hr : TerminalState before stopped right) : left = right := by
  cases stopped with
  | none => exact hl.trans hr.symm
  | some outcome =>
    cases ho : outcome.resource with
    | some state =>
      simp only [TerminalState, ho] at hl hr
      exact hl.trans hr.symm
    | none =>
      simp only [TerminalState, ho] at hl hr
      exact hl.unique hr

theorem PrimitiveTrace.stopped_state {step : desc.Step} {env : Slice Bool}
    {prior : desc.Packet} {before : desc.State} {outcome : desc.Outcome}
    (h : PrimitiveTrace step env prior before (.Stopped outcome)) :
    ∃ after, TerminalState before (some outcome) after ∧ FaultReplay before after outcome.trace.val := by
  obtain ⟨bit, _, h⟩ := h
  split at h
  · obtain ⟨_, heq, _, _, ho, ht⟩ := h
    cases heq
    exact ⟨before, by simp [TerminalState, ho], FaultReplay.no_writes before (by simp [ht, writeBits])⟩
  · split at h
    · obtain ⟨_, heq, _, _, ho, ht⟩ := h
      cases heq
      exact ⟨before, by simp [TerminalState, ho], FaultReplay.no_writes before (by simp [ht, writeBits])⟩
    · obtain ⟨after, ha, h⟩ := h
      cases hk : step.kind with
      | Append => simp [hk] at h
      | RefuseAfterAppend =>
        simp only [hk] at h
        obtain ⟨_, heq, _, _, ho, ht⟩ := h
        cases heq
        exact ⟨after, by simp [TerminalState, ho], ha.replay (by simp [ht, writeBits])⟩
      | FaultAfterAppend =>
        simp only [hk] at h
        obtain ⟨_, heq, _, _, ho, ht⟩ := h
        cases heq
        have hr := ha.replay (events := outcome.trace.val) (by simp [ht, writeBits])
        exact ⟨after, by simpa [TerminalState, ho] using hr, hr⟩

def initialPacket (state : desc.State) : desc.Packet :=
  { value := false, view := state,
    witness := { before := state.epoch, after := state.epoch, bit := false, tag := false } }

/-- State and prior are loop variables; a stopped outcome carries its own terminal state. -/
inductive ExecutionPrefix (program : desc.Program) (env : Slice Bool) (initial : desc.State) :
    Nat → desc.State → desc.Packet → List desc.Packet → List desc.Event → Option desc.Outcome → Prop
  | start : ExecutionPrefix program env initial 0 initial (initialPacket initial) [] [] none
  | returned {index before prior history trace packet after}
      (previous : ExecutionPrefix program env initial index before prior history trace none)
      (hi : index < program.steps.val.length)
      (step : PrimitiveTrace program.steps.val[index] env prior before (.Returned packet after)) :
      ExecutionPrefix program env initial (index + 1) after packet
        (history ++ [packet]) (trace ++ [.Write after.key packet.value]) none
  | stopped {index before prior history trace outcome}
      (previous : ExecutionPrefix program env initial index before prior history trace none)
      (hi : index < program.steps.val.length)
      (step : PrimitiveTrace program.steps.val[index] env prior before (.Stopped outcome)) :
      ExecutionPrefix program env initial (index + 1) before prior
        (history ++ outcome.history.val) (trace ++ outcome.trace.val) (some outcome)

/-- Every running prefix supplies its next read with a packet at the current state. -/
theorem ExecutionPrefix.current_packet {program : desc.Program} {env : Slice Bool}
    {initial state : desc.State} {index : Nat} {prior : desc.Packet}
    {history : List desc.Packet} {trace : List desc.Event}
    (h : ExecutionPrefix program env initial index state prior history trace none) :
    prior.view = state := by
  cases h with
  | start => rfl
  | returned previous hi step =>
    obtain ⟨_, _, _, _, rfl⟩ := step.returned
    rfl

theorem ExecutionPrefix.observations {program : desc.Program} {env : Slice Bool}
    {initial state : desc.State} {index : Nat} {prior : desc.Packet}
    {history : List desc.Packet} {trace : List desc.Event} {stopped : Option desc.Outcome}
    (h : ExecutionPrefix program env initial index state prior history trace stopped) :
    state.key = initial.key ∧
      (∀ packet ∈ history, packet.view.key = initial.key ∧ packet.value = packet.witness.bit) ∧
      ∀ event ∈ trace, EventAt initial.key event := by
  induction h with
  | start => simp
  | returned previous hi step ih =>
    obtain ⟨_, bit, _, ha, rfl⟩ := step.returned
    refine ⟨ha.1.trans ih.1, ?_, ?_⟩
    · simp only [List.forall_mem_append, List.forall_mem_singleton]
      exact ⟨ih.2.1, by simp [receipt, ha.1, ih.1]⟩
    · simp only [List.forall_mem_append, List.forall_mem_singleton]
      exact ⟨ih.2.2, by simp [EventAt, ha.1, ih.1]⟩
  | stopped previous hi step ih =>
    have hs := step.stopped_observations
    refine ⟨ih.1, ?_, ?_⟩
    · intro packet hp
      rcases List.mem_append.mp hp with hp | hp
      · exact ih.2.1 packet hp
      · have hv := hs.1 packet hp
        exact ⟨hv.1.trans ih.1, hv.2.2⟩
    · intro event he
      rcases List.mem_append.mp he with he | he
      · exact ih.2.2 event he
      · simpa [ih.1] using hs.2 event he

theorem ExecutionPrefix.realized_state {program : desc.Program} {env : Slice Bool}
    {initial state : desc.State} {index : Nat} {prior : desc.Packet}
    {history : List desc.Packet} {trace : List desc.Event} {stopped : Option desc.Outcome}
    (h : ExecutionPrefix program env initial index state prior history trace stopped) :
    ∃ after, TerminalState state stopped after ∧ FaultReplay initial after trace := by
  induction h with
  | start => exact ⟨_, rfl, FaultReplay.no_writes _ rfl⟩
  | returned previous hi step ih =>
    obtain ⟨_, heq, hr⟩ := ih
    change _ = _ at heq
    subst heq
    obtain ⟨_, bit, _, ha, rfl⟩ := step.returned
    exact ⟨_, rfl, hr.trans (ha.replay rfl)⟩
  | stopped previous hi step ih =>
    obtain ⟨_, heq, hr⟩ := ih
    change _ = _ at heq
    subst heq
    obtain ⟨after, ht, hs⟩ := step.stopped_state
    exact ⟨after, ht, hr.trans hs⟩

def CompletePrefix (program : desc.Program) (env : Slice Bool) (initial state : desc.State)
    (history : List desc.Packet) (trace : List desc.Event) (stopped : Option desc.Outcome) : Prop :=
  ∃ index prior, ExecutionPrefix program env initial index state prior history trace stopped ∧
    (index = program.steps.val.length ∨ stopped.isSome = true)

/-- Completed evaluation covers the entire source or ends at its first stopped step. -/
def RunProvenance (program : desc.Program) (env : Slice Bool) (initial : desc.State)
    (outcome : desc.Outcome) : Prop :=
  ∃ index state prior stopped,
    ExecutionPrefix program env initial index state prior outcome.history.val outcome.trace.val stopped ∧
      match stopped with
      | none => index = program.steps.val.length ∧ outcome.tag = .Ok ∧ outcome.resource = some state
      | some terminal => outcome.tag = terminal.tag ∧ outcome.resource = terminal.resource

/-- The terminal state is separate from the generated loop's retained pre-stop variables. -/
def RunState (program : desc.Program) (env : Slice Bool) (initial : desc.State)
    (outcome : desc.Outcome) (after : desc.State) : Prop :=
  ∃ index state prior stopped,
    ExecutionPrefix program env initial index state prior outcome.history.val outcome.trace.val stopped ∧
      (match stopped with
      | none => index = program.steps.val.length ∧ outcome.tag = .Ok ∧ outcome.resource = some state
      | some terminal => outcome.tag = terminal.tag ∧ outcome.resource = terminal.resource) ∧
      TerminalState state stopped after

theorem RunProvenance.realized_state {program : desc.Program} {env : Slice Bool}
    {initial : desc.State} {outcome : desc.Outcome} (h : RunProvenance program env initial outcome) :
    ∃ after, RunState program env initial outcome after ∧ FaultReplay initial after outcome.trace.val := by
  obtain ⟨index, state, prior, stopped, hp, hf⟩ := h
  obtain ⟨after, ht, hr⟩ := hp.realized_state
  exact ⟨after, ⟨index, state, prior, stopped, hp, hf, ht⟩, hr⟩

theorem RunState.replay {program : desc.Program} {env : Slice Bool}
    {initial after : desc.State} {outcome : desc.Outcome}
    (h : RunState program env initial outcome after) : FaultReplay initial after outcome.trace.val := by
  obtain ⟨_, _, _, _, hp, _, ht⟩ := h
  obtain ⟨realized, he, hr⟩ := hp.realized_state
  have heq := ht.unique he
  subst realized
  exact hr

theorem RunState.returned {program : desc.Program} {env : Slice Bool}
    {initial after returned : desc.State} {outcome : desc.Outcome}
    (h : RunState program env initial outcome after) (ho : outcome.resource = some returned) :
    after = returned := by
  obtain ⟨index, state, prior, stopped, _, hf, ht⟩ := h
  cases stopped with
  | none =>
    simp only [TerminalState] at ht
    rw [ho] at hf
    cases hf.2.2
    exact ht
  | some terminal =>
    simp only [TerminalState, ← hf.2, ho] at ht
    exact ht

theorem RunProvenance.observations {program : desc.Program} {env : Slice Bool}
    {initial : desc.State} {outcome : desc.Outcome} (h : RunProvenance program env initial outcome) :
    (∀ packet ∈ outcome.history.val, packet.view.key = initial.key ∧ packet.value = packet.witness.bit) ∧
      ∀ event ∈ outcome.trace.val, EventAt initial.key event := by
  obtain ⟨_, _, _, _, hp, _⟩ := h
  exact hp.observations.2


end Desc

/-- info: 'Desc.receipt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.receipt

/-- info: 'Desc.AppendTransition' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.AppendTransition

/-- info: 'Desc.AppendTransition.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.AppendTransition.replay

/-- info: 'Desc.RefusalTrace' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.RefusalTrace

/-- info: 'Desc.PrimitiveTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.PrimitiveTrace

/-- info: 'Desc.PrimitiveTrace.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.PrimitiveTrace.returned

/-- info: 'Desc.EventAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.EventAt

/-- info: 'Desc.PrimitiveTrace.stopped_observations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.PrimitiveTrace.stopped_observations

/-- info: 'Desc.TerminalState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.TerminalState

/-- info: 'Desc.TerminalState.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.TerminalState.unique

/-- info: 'Desc.PrimitiveTrace.stopped_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.PrimitiveTrace.stopped_state

/-- info: 'Desc.initialPacket' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.initialPacket

/-- info: 'Desc.ExecutionPrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.ExecutionPrefix

/-- info: 'Desc.ExecutionPrefix.current_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.ExecutionPrefix.current_packet

/-- info: 'Desc.ExecutionPrefix.observations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.ExecutionPrefix.observations

/-- info: 'Desc.ExecutionPrefix.realized_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.ExecutionPrefix.realized_state

/-- info: 'Desc.CompletePrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.CompletePrefix

/-- info: 'Desc.RunProvenance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.RunProvenance

/-- info: 'Desc.RunState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.RunState

/-- info: 'Desc.RunProvenance.realized_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.RunProvenance.realized_state

/-- info: 'Desc.RunState.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.RunState.replay

/-- info: 'Desc.RunState.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.RunState.returned

/-- info: 'Desc.RunProvenance.observations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.RunProvenance.observations
