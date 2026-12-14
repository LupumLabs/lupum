import Desc.OwnershipEvaluation

open Aeneas Aeneas.Std Result
open affectio

namespace Desc.ProvenanceExamples

theorem no_implicit_close {program : desc.Program} {env : Slice Bool} {state : desc.State}
    {outcome : desc.Outcome} (h : RunProvenance program env state outcome)
    (key written : Std.Usize) : .Close key written ∉ outcome.trace.val := by
  intro hm
  exact h.observations.2 _ hm

theorem no_foreign_write {program : desc.Program} {env : Slice Bool} {state : desc.State}
    {outcome : desc.Outcome} (h : RunProvenance program env state outcome)
    {key : Std.Usize} (hne : key ≠ state.key) (bit : Bool) :
    .Write key bit ∉ outcome.trace.val := by
  intro hm
  exact hne (h.observations.2 _ hm)

theorem no_fabricated_packet {program : desc.Program} {env : Slice Bool} {state : desc.State}
    {outcome : desc.Outcome} (h : RunProvenance program env state outcome)
    {packet : desc.Packet} (hne : packet.value ≠ packet.witness.bit) :
    packet ∉ outcome.history.val := by
  intro hm
  exact hne (h.observations.1 _ hm).2

theorem receipt_binds_actual_transition {step : desc.Step} {env : Slice Bool}
    {prior packet : desc.Packet} {before after : desc.State}
    (hs : ScopedTerm env.val.length step.term) (hroom : before.prefix.val.length < Usize.max)
    (hr : desc.primitive step env prior before = ok (.Returned packet after)) :
    packet.view = after ∧ packet.witness.before = before.epoch ∧
      packet.witness.after = after.epoch ∧ packet.witness.tag = step.tag ∧
      after.epoch.val = before.epoch.val + 1 ∧ after.allowance.val + 1 = before.allowance.val := by
  obtain ⟨result, heq, _, hp⟩ := primitive_total step env prior before hs hroom
  rw [hr] at heq
  cases heq
  obtain ⟨_, bit, _, ht, rfl⟩ := hp.returned
  exact ⟨rfl, rfl, rfl, rfl, ht.2.2.2⟩

theorem faulting_step_keeps_write {step : desc.Step} {env : Slice Bool} {prior : desc.Packet}
    {before : desc.State} {outcome : desc.Outcome}
    (h : PrimitiveTrace step env prior before (.Stopped outcome))
    (hk : step.kind = .FaultAfterAppend) (ha : before.allowance ≠ 0#u64)
    (he : before.epoch ≠ core.num.U64.MAX) :
    ∃ bit, desc.read step.term env prior before = ok bit ∧
      outcome.tag = .Fault ∧ outcome.resource = none ∧ outcome.history.val = [] ∧
      outcome.trace.val = [.Write before.key bit, .Fault] := by
  obtain ⟨bit, hr, hp⟩ := h
  simp only [ha, he, hk, ↓reduceIte] at hp
  obtain ⟨_, _, terminal, heq, ht, hh, ho, htrace⟩ := hp
  cases heq
  exact ⟨bit, hr, ht, ho, hh, htrace⟩

theorem domain_refusal_keeps_receipt {step : desc.Step} {env : Slice Bool} {prior : desc.Packet}
    {before : desc.State} {outcome : desc.Outcome}
    (h : PrimitiveTrace step env prior before (.Stopped outcome))
    (hk : step.kind = .RefuseAfterAppend) (ha : before.allowance ≠ 0#u64)
    (he : before.epoch ≠ core.num.U64.MAX) :
    ∃ bit after, AppendTransition before bit after ∧ outcome.resource = some after ∧
      outcome.history.val = [receipt step bit before after] ∧
      outcome.trace.val = [.Write before.key bit, .RefuseDomain] := by
  obtain ⟨bit, _, hp⟩ := h
  simp only [ha, he, hk, ↓reduceIte] at hp
  obtain ⟨after, ht, terminal, heq, _, hh, ho, htrace⟩ := hp
  cases heq
  exact ⟨bit, after, ht, ho, hh, htrace⟩

theorem terminal_state_keeps_all_writes {program : desc.Program} {env : Slice Bool}
    {initial after : desc.State} {outcome : desc.Outcome}
    (h : RunState program env initial outcome after) :
    after.prefix.val = initial.prefix.val ++ writeBits outcome.trace.val := h.replay.prefix_eq

theorem fault_replay_matches_terminal_state {program : desc.Program} {env : Slice Bool}
    {initial after stored : desc.State} {outcome : desc.Outcome}
    (h : RunState program env initial outcome after)
    (replayed : FaultReplay initial stored outcome.trace.val) : stored = after :=
  replayed.unique h.replay


end Desc.ProvenanceExamples

/-- info: 'Desc.ProvenanceExamples.no_implicit_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.ProvenanceExamples.no_implicit_close

/-- info: 'Desc.ProvenanceExamples.no_foreign_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.ProvenanceExamples.no_foreign_write

/-- info: 'Desc.ProvenanceExamples.no_fabricated_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.ProvenanceExamples.no_fabricated_packet

/-- info: 'Desc.ProvenanceExamples.receipt_binds_actual_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.ProvenanceExamples.receipt_binds_actual_transition

/-- info: 'Desc.ProvenanceExamples.faulting_step_keeps_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.ProvenanceExamples.faulting_step_keeps_write

/-- info: 'Desc.ProvenanceExamples.domain_refusal_keeps_receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.ProvenanceExamples.domain_refusal_keeps_receipt

/-- info: 'Desc.ProvenanceExamples.terminal_state_keeps_all_writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.ProvenanceExamples.terminal_state_keeps_all_writes

/-- info: 'Desc.ProvenanceExamples.fault_replay_matches_terminal_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.ProvenanceExamples.fault_replay_matches_terminal_state
