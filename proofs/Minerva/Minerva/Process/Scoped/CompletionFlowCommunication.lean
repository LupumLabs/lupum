import Minerva.Process.Scoped.CompletionFlowSafety
import Minerva.Process.Scoped.Zipper

set_option autoImplicit false

/-! Checked flow bounds apply to the actual metadata of every crossing reduction.
The cut may use any partition; no designated communication partner is selected.
These bounds establish admission and payload provenance, not native custody. -/

namespace Minerva.Process.Scoped.Completion.Flow

theorem ClosureSafe.output_bounds {k n : ℕ} {ports : Ports k} {envelope : Envelope}
    {output : OutputId} {subject payload : Fin n} {body : Process n}
    {actual : Environment n}
    (safe : ClosureSafe ports envelope (.output output subject payload body actual)) :
    AllowedSubject ports (.output output) (some (actual subject)) ∧
      actual payload ∈ envelope.messageBound (actual subject) := by
  obtain ⟨bound, matched, checked⟩ := safe
  exact ⟨checked.1 (actual subject) (matched subject),
    checked.2.1 (actual subject) (matched subject) (matched payload)⟩

theorem ClosureSafe.input_bounds {k n : ℕ} {ports : Ports k} {envelope : Envelope}
    {input : InputId} {subject : Fin n} {body : Process (n + 1)}
    {actual : Environment n}
    (safe : ClosureSafe ports envelope (.input input subject body actual)) :
    AllowedSubject ports (.input input) (some (actual subject)) ∧
      envelope.messageBound (actual subject) ⊆ envelope.inputBound input := by
  obtain ⟨bound, matched, checked⟩ := safe
  exact ⟨checked.1 (actual subject) (matched subject),
    checked.2.1 (actual subject) (matched subject)⟩

theorem StateSafe.send_bounds {k : ℕ} {ports : Ports k} {envelope : Envelope}
    {before after : Zipper.Cut} {output : OutputId} {input : InputId}
    {subject payload : Origin} (safe : StateSafe ports envelope before.erase)
    (step : Zipper.Step before (.send output input subject payload) after) :
    AllowedSubject ports (.output output) (some subject) ∧
      AllowedSubject ports (.input input) (some subject) ∧
      payload ∈ envelope.messageBound subject ∧ payload ∈ envelope.inputBound input := by
  cases step with
  | send output input subject payload receiver left right sender recipient component peer allocated matching =>
    have sent := (safe (.output output subject payload left sender)
      (by simp [Zipper.Cut.erase])).output_bounds
    have heard := (safe (.input input receiver right recipient)
      (by simp [Zipper.Cut.erase])).input_bounds
    exact ⟨sent.1, matching ▸ heard.1, sent.2,
      heard.2 (matching ▸ sent.2)⟩

theorem StateSafe.receive_bounds {k : ℕ} {ports : Ports k} {envelope : Envelope}
    {before after : Zipper.Cut} {output : OutputId} {input : InputId}
    {subject payload : Origin} (safe : StateSafe ports envelope before.erase)
    (step : Zipper.Step before (.receive output input subject payload) after) :
    AllowedSubject ports (.output output) (some subject) ∧
      AllowedSubject ports (.input input) (some subject) ∧
      payload ∈ envelope.messageBound subject ∧ payload ∈ envelope.inputBound input := by
  cases step with
  | receive output input subject payload receiver left right sender recipient component peer allocated matching =>
    have sent := (safe (.output output subject payload left sender)
      (by simp [Zipper.Cut.erase])).output_bounds
    have heard := (safe (.input input receiver right recipient)
      (by simp [Zipper.Cut.erase])).input_bounds
    exact ⟨sent.1, matching ▸ heard.1, sent.2,
      heard.2 (matching ▸ sent.2)⟩

/-- A raw reached endpoint keeps the certificate under every partition of its closures. -/
theorem VerifiedEnvelope.cut_safe {k : ℕ} {source : Source} {ports : Ports k}
    (verified : VerifiedEnvelope source ports) {word : List Action} {cut : Zipper.Cut}
    (path : Scoped.system.Path word source.initial cut.erase) :
    StateSafe ports verified.envelope cut.erase :=
  path_safe path verified.valid.initial_safe

theorem VerifiedEnvelope.send_bounds {k : ℕ} {source : Source} {ports : Ports k}
    (verified : VerifiedEnvelope source ports) {word : List Action}
    {before after : Zipper.Cut} {output : OutputId} {input : InputId}
    {subject payload : Origin} (path : Scoped.system.Path word source.initial before.erase)
    (step : Zipper.Step before (.send output input subject payload) after) :
    AllowedSubject ports (.output output) (some subject) ∧
      AllowedSubject ports (.input input) (some subject) ∧
      payload ∈ verified.envelope.messageBound subject ∧
      payload ∈ verified.envelope.inputBound input :=
  (verified.cut_safe path).send_bounds step

theorem VerifiedEnvelope.receive_bounds {k : ℕ} {source : Source} {ports : Ports k}
    (verified : VerifiedEnvelope source ports) {word : List Action}
    {before after : Zipper.Cut} {output : OutputId} {input : InputId}
    {subject payload : Origin} (path : Scoped.system.Path word source.initial before.erase)
    (step : Zipper.Step before (.receive output input subject payload) after) :
    AllowedSubject ports (.output output) (some subject) ∧
      AllowedSubject ports (.input input) (some subject) ∧
      payload ∈ verified.envelope.messageBound subject ∧
      payload ∈ verified.envelope.inputBound input :=
  (verified.cut_safe path).receive_bounds step

end Minerva.Process.Scoped.Completion.Flow

/-- info: 'Minerva.Process.Scoped.Completion.Flow.ClosureSafe.output_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.ClosureSafe.output_bounds

/-- info: 'Minerva.Process.Scoped.Completion.Flow.ClosureSafe.input_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.ClosureSafe.input_bounds

/-- info: 'Minerva.Process.Scoped.Completion.Flow.StateSafe.send_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.StateSafe.send_bounds

/-- info: 'Minerva.Process.Scoped.Completion.Flow.StateSafe.receive_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.StateSafe.receive_bounds

/-- info: 'Minerva.Process.Scoped.Completion.Flow.VerifiedEnvelope.cut_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.VerifiedEnvelope.cut_safe

/-- info: 'Minerva.Process.Scoped.Completion.Flow.VerifiedEnvelope.send_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.VerifiedEnvelope.send_bounds

/-- info: 'Minerva.Process.Scoped.Completion.Flow.VerifiedEnvelope.receive_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.VerifiedEnvelope.receive_bounds
