import Desc.Source

open Aeneas Aeneas.Std Result
open affectio vav_core

namespace Desc.Source

theorem stopped_tag {step : desc.Step} {env : Slice Bool} {prior : desc.Packet}
    {before : desc.State} {outcome : desc.Outcome}
    (h : PrimitiveTrace step env prior before (.Stopped outcome)) : outcome.tag ≠ .Ok := by
  obtain ⟨bit, _, h⟩ := h
  repeat' first
    | simp_all [RefusalTrace]
    | split at h
    | obtain ⟨_, h⟩ := h

theorem running_lengths {program : desc.Program} {env : Slice Bool} {initial state : desc.State}
    {index : Nat} {prior : desc.Packet} {history : List desc.Packet} {trace : List desc.Event}
    {stopped : Option desc.Outcome}
    (h : ExecutionPrefix program env initial index state prior history trace stopped)
    (running : stopped = none) :
    trace.length = index ∧ state.prefix.val.length = initial.prefix.val.length + index := by
  induction h with
  | start => simp
  | returned previous _ step ih =>
    obtain ⟨_, _, _, transition, _⟩ := step.returned
    have lengths := ih rfl
    simp only [List.length_append, List.length_singleton, transition.2.2.1]
    omega
  | stopped => cases running

theorem terminal_tag {program : desc.Program} {env : Slice Bool} {initial state : desc.State}
    {index : Nat} {prior : desc.Packet} {history : List desc.Packet} {trace : List desc.Event}
    {stopped : Option desc.Outcome} (terminal : desc.Outcome)
    (path : ExecutionPrefix program env initial index state prior history trace stopped)
    (ended : stopped = some terminal) : terminal.tag ≠ .Ok := by
  cases path with
  | start => cases ended
  | returned => cases ended
  | stopped _ _ step => cases ended; exact stopped_tag step

theorem successful_lengths {program : desc.Program} {env : Slice Bool} {initial state : desc.State}
    {outcome : desc.Outcome} (h : RunProvenance program env initial outcome)
    (success : outcome.tag = .Ok) (returned : outcome.resource = some state) :
    outcome.trace.val.length = program.steps.val.length ∧
    state.prefix.val.length = initial.prefix.val.length + program.steps.val.length := by
  obtain ⟨index, current, prior, stopped, path, complete⟩ := h
  cases stopped with
  | none =>
    obtain ⟨rfl, _, actual⟩ := complete
    have same : current = state := Option.some.inj (actual.symm.trans returned)
    subst current
    exact running_lengths path rfl
  | some terminal =>
    have bad : terminal.tag ≠ .Ok := terminal_tag terminal path rfl
    exact (bad (complete.1.symm.trans success)).elim

/-- Two slots of prefix room and four trace slots discharge both runtime calls. -/
theorem Ready.ofBounds {source : owned.Source} (checked : Checked source)
    (inputs : Inputs checked.program) {before : desc.Store} {origin : Claim} {frame : List Claim}
    (owns : Owns before (origin :: frame))
    (prefixRoom : origin.state.prefix.val.length + 2 ≤ Usize.max)
    (trace : before.trace.val.length + 4 ≤ Usize.max) : Ready checked inputs before origin frame := by
  refine ⟨owns, ⟨?_, ?_⟩, ?_⟩
  · simpa [first, request, primitive] using (show origin.state.prefix.val.length + 1 ≤ Usize.max by omega)
  · simpa [first, request, primitive] using (show before.trace.val.length + 2 ≤ Usize.max by omega)
  · intro outcome renewed after packet _ post success
    have lengths := successful_lengths post.provenance success packet.resource
    have ht := congrArg List.length post.trace
    simp only [first, request, primitive, List.length_singleton] at lengths
    simp only [List.length_append, lengths.1] at ht
    constructor
    · simp only [next, request, primitive, List.length_singleton]
      omega
    · simp only [next, request, primitive, List.length_singleton]
      omega

end Desc.Source

/-- info: 'Desc.Source.stopped_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Source.stopped_tag

/-- info: 'Desc.Source.running_lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Source.running_lengths

/-- info: 'Desc.Source.terminal_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Source.terminal_tag

/-- info: 'Desc.Source.successful_lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Source.successful_lengths

/-- info: 'Desc.Source.Ready.ofBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Source.Ready.ofBounds
